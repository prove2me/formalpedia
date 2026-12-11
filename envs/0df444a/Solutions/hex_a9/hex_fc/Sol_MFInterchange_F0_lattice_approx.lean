-- Prove2me | solution 1 for MFInterchange.F0_lattice_approx
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T03:57:12.447709+00:00
-- url     : https://prove2.me/submissions/1dc88ac8-8ad2-4612-bd16-da8854d56db9

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace F0Aux
open MFInterchange

/-- Extend a row vector by zeros. -/
def ext {d : ℕ} (r : Fin d → ℕ) (i : ℕ) : ℕ := if h : i < d then r ⟨i, h⟩ else 0

theorem ext_anti {d : ℕ} {r : Fin d → ℕ} (hr : Antitone r) : Antitone (ext r) := by
  intro i j hij
  unfold ext
  by_cases hj : j < d
  · rw [dif_pos hj, dif_pos (lt_of_le_of_lt hij hj)]
    exact hr (Fin.mk_le_mk.mpr hij)
  · rw [dif_neg hj]; exact Nat.zero_le _

/-- The Young diagram with row lengths `r`. -/
def diag {d : ℕ} (r : Fin d → ℕ) (hr : Antitone r) : YoungDiagram where
  cells := (Finset.range d ×ˢ Finset.range (ext r 0)).filter fun c => c.2 < ext r c.1
  isLowerSet := by
    rintro ⟨i2, j2⟩ ⟨i1, j1⟩ ⟨hi : i1 ≤ i2, hj : j1 ≤ j2⟩ hcell
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq]
      at hcell ⊢
    have h1 := ext_anti hr hi
    have h2 := ext_anti hr (Nat.zero_le i1)
    refine ⟨⟨by omega, by omega⟩, by omega⟩

theorem mem_diag {d : ℕ} {r : Fin d → ℕ} {hr : Antitone r} (i j : ℕ) :
    (i, j) ∈ diag r hr ↔ j < ext r i := by
  change (i, j) ∈ (Finset.range d ×ˢ Finset.range (ext r 0)).filter _ ↔ _
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    have h2 := ext_anti hr (Nat.zero_le i)
    refine ⟨⟨?_, by omega⟩, h⟩
    by_contra hi
    simp [ext, hi] at h

theorem rowLen_diag {d : ℕ} {r : Fin d → ℕ} {hr : Antitone r} (i : ℕ) :
    (diag r hr).rowLen i = ext r i := by
  apply le_antisymm
  · by_contra h
    rw [not_le] at h
    have := (YoungDiagram.mem_iff_lt_rowLen (μ := diag r hr)).mpr h
    rw [mem_diag] at this
    omega
  · by_contra h
    rw [not_le] at h
    have := (mem_diag (hr := hr) i _).mpr h
    rw [YoungDiagram.mem_iff_lt_rowLen] at this
    omega

theorem colLen_diag {d : ℕ} {r : Fin d → ℕ} {hr : Antitone r} : (diag r hr).colLen 0 ≤ d := by
  by_contra h
  rw [not_le] at h
  have := (YoungDiagram.mem_iff_lt_colLen (μ := diag r hr) (i := d) (j := 0)).mpr h
  rw [mem_diag] at this
  simp [ext] at this

theorem card_eq_sum (μ : YoungDiagram) (d : ℕ) (h : μ.colLen 0 ≤ d) :
    μ.card = ∑ i : Fin d, μ.rowLen i := by
  have h' : μ.card = ∑ i ∈ Finset.range d, μ.rowLen i := by
    simp_rw [YoungDiagram.rowLen_eq_card]
    apply Finset.card_eq_sum_card_fiberwise
    exact fun c hc => Finset.mem_range.mpr ((YoungDiagram.mem_iff_lt_colLen.mp hc).trans_le
      ((μ.colLen_anti 0 c.2 c.2.zero_le).trans h))
  rw [h', ← Fin.sum_univ_eq_sum_range (fun i => μ.rowLen i)]

/-- The element of `Ω_{n,d}` with row vector `r`. -/
def mkOmega {d n : ℕ} (r : Fin d → ℕ) (hr : Antitone r) (hs : ∑ i, r i = n) : Omega d n :=
  ⟨diag r hr, by
    rw [card_eq_sum _ d colLen_diag, ← hs]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rowLen_diag]; simp [ext], colLen_diag⟩

theorem rows_mkOmega {d n : ℕ} (r : Fin d → ℕ) (hr : Antitone r) (hs : ∑ i, r i = n) (i : Fin d) :
    rows (mkOmega r hr hs) i = r i := by
  simp [rows, mkOmega, rowLen_diag, ext]


/-! ### Part (i): lattice points lie in the ordered simplex -/

theorem sum_rows {d n : ℕ} (lam : Omega d n) : ∑ i, (rows lam i : ℝ) = n := by
  have h := card_eq_sum lam.val d lam.property.2
  rw [lam.property.1] at h
  exact_mod_cast h.symm

theorem xOf_mem {d n : ℕ} (hn : 0 < n) (lam : Omega d n) : xOf lam ∈ orderedSimplex d := by
  refine ⟨fun i j hij => ?_, fun i => by unfold xOf; positivity, ?_⟩
  · unfold xOf
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast lam.val.rowLen_anti i j hij
  · unfold xOf
    rw [← Finset.sum_div, sum_rows, div_self]
    exact_mod_cast hn.ne'

theorem coord_le_one {d : ℕ} {x : Fin d → ℝ} (hx : x ∈ orderedSimplex d) (i : Fin d) :
    x i ≤ 1 := by
  obtain ⟨-, hnn, hs⟩ := hx
  have := Finset.single_le_sum (f := x) (fun j _ => hnn j) (Finset.mem_univ i)
  linarith

theorem orderedSimplex_compact (d : ℕ) : IsCompact (orderedSimplex d) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have h1 : orderedSimplex d = (⋂ i : Fin d, ⋂ j : Fin d, {x : Fin d → ℝ | i ≤ j → x j ≤ x i}) ∩
        ((⋂ i : Fin d, {x : Fin d → ℝ | 0 ≤ x i}) ∩ {x | ∑ i, x i = 1}) := by
      ext x
      simp only [orderedSimplex, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨fun i j hij => h1 hij, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨fun i j hij => h1 i j hij, h2, h3⟩
    rw [h1]
    refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j => ?_)
      (IsClosed.inter (isClosed_iInter fun i => ?_) ?_)
    · have : {x : Fin d → ℝ | i ≤ j → x j ≤ x i} =
          if i ≤ j then {x | x j ≤ x i} else Set.univ := by
        split_ifs with h <;> ext x <;> simp [h]
      rw [this]; split_ifs
      · exact isClosed_le (continuous_apply j) (continuous_apply i)
      · exact isClosed_univ
    · exact isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun x hx => ?_⟩
    have hnn := hx.2.1
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn i)]
    exact coord_le_one hx i

theorem Fβ_continuous (d : ℕ) (β : ℝ) : Continuous (Fβ (d := d) β) := by
  unfold Fβ entropy
  exact (continuous_const.mul (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)).add
    (continuous_finsetSum _ fun i _ => Real.continuous_negMulLog.comp (continuous_apply i))

theorem bdd (d : ℕ) (β : ℝ) : BddAbove (Fβ β '' orderedSimplex d) :=
  ((orderedSimplex_compact d).image (Fβ_continuous d β)).isBounded.bddAbove

theorem le_F0 {d : ℕ} (β : ℝ) {x : Fin d → ℝ} (hx : x ∈ orderedSimplex d) : Fβ β x ≤ F0 d β :=
  le_csSup (bdd d β) (Set.mem_image_of_mem _ hx)

theorem exists_max (d : ℕ) (hd : 1 ≤ d) (β : ℝ) :
    ∃ m ∈ orderedSimplex d, Fβ β m = F0 d β := by
  have hne : (orderedSimplex d).Nonempty := by
    refine ⟨unif d, fun i j _ => le_rfl, fun i => by unfold unif; positivity, ?_⟩
    simp only [unif, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    field_simp
  obtain ⟨m, hm, hmax⟩ :=
    (orderedSimplex_compact d).exists_isMaxOn hne (Fβ_continuous d β).continuousOn
  refine ⟨m, hm, ?_⟩
  unfold F0
  refine (IsGreatest.csSup_eq ⟨Set.mem_image_of_mem _ hm, ?_⟩).symm
  rintro _ ⟨y, hy, rfl⟩
  exact hmax hy

/-! ### Rounding a point of the ordered simplex to a diagram -/

theorem sum_ite_split {d : ℕ} (i0 : Fin d) (A : ℝ) (g : Fin d → ℝ) :
    ∑ i, (if i = i0 then A else g i) = A - g i0 + ∑ i, g i := by
  have h : ∀ i, (if i = i0 then A else g i) = g i + (if i = i0 then A - g i0 else 0) := by
    intro i
    by_cases h : i = i0
    · subst h; simp
    · simp [h]
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  ring

/-- `⌊n m_i⌋`. -/
noncomputable def fl {d : ℕ} (n : ℕ) (m : Fin d → ℝ) (i : Fin d) : ℕ := ⌊(n : ℝ) * m i⌋₊

/-- `∑_{i ≠ i0} ⌊n m_i⌋`. -/
noncomputable def Sx {d : ℕ} (n : ℕ) (m : Fin d → ℝ) (i0 : Fin d) : ℕ :=
  ∑ i, if i = i0 then 0 else fl n m i

/-- The rounded row vector. -/
noncomputable def rr {d : ℕ} (n : ℕ) (m : Fin d → ℝ) (i0 : Fin d) (i : Fin d) : ℕ :=
  if i = i0 then n - Sx n m i0 else fl n m i

/-- The total rounding error `∑_{i ≠ i0} (n m_i − ⌊n m_i⌋)`. -/
noncomputable def T {d : ℕ} (n : ℕ) (m : Fin d → ℝ) (i0 : Fin d) : ℝ :=
  ∑ i, if i = i0 then 0 else ((n : ℝ) * m i - fl n m i)

theorem fl_le {d n : ℕ} {m : Fin d → ℝ} (hm : m ∈ orderedSimplex d) (i : Fin d) :
    (fl n m i : ℝ) ≤ n * m i :=
  Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hm.2.1 i))

theorem lt_fl {d n : ℕ} (m : Fin d → ℝ) (i : Fin d) : (n : ℝ) * m i < fl n m i + 1 :=
  Nat.lt_floor_add_one _

theorem T_nonneg {d n : ℕ} {m : Fin d → ℝ} (hm : m ∈ orderedSimplex d) (i0 : Fin d) :
    0 ≤ T n m i0 := by
  unfold T
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs
  · exact le_rfl
  · linarith [fl_le (n := n) hm i]

theorem T_le {d n : ℕ} (m : Fin d → ℝ) (i0 : Fin d) : T n m i0 ≤ (d : ℝ) - 1 := by
  have h : T n m i0 ≤ ∑ i : Fin d, (if i = i0 then (0 : ℝ) else 1) := by
    unfold T
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · exact le_rfl
    · linarith [lt_fl (n := n) m i]
  rw [sum_ite_split] at h
  simp at h
  linarith

theorem Sx_eq {d n : ℕ} {m : Fin d → ℝ} (hm : m ∈ orderedSimplex d) (i0 : Fin d) :
    (Sx n m i0 : ℝ) = n - n * m i0 - T n m i0 := by
  unfold Sx T
  push_cast
  rw [sum_ite_split, sum_ite_split, Finset.sum_sub_distrib, ← Finset.mul_sum, hm.2.2]
  ring

theorem Sx_le {d n : ℕ} {m : Fin d → ℝ} (hm : m ∈ orderedSimplex d) (i0 : Fin d) :
    Sx n m i0 ≤ n := by
  have h := Sx_eq (n := n) hm i0
  have h1 := T_nonneg (n := n) hm i0
  have h2 : 0 ≤ (n : ℝ) * m i0 := mul_nonneg (Nat.cast_nonneg _) (hm.2.1 i0)
  have : (Sx n m i0 : ℝ) ≤ n := by linarith
  exact_mod_cast this

theorem rr_i0 {d n : ℕ} {m : Fin d → ℝ} (hm : m ∈ orderedSimplex d) (i0 : Fin d) :
    (rr n m i0 i0 : ℝ) = n * m i0 + T n m i0 := by
  unfold rr
  rw [if_pos rfl, Nat.cast_sub (Sx_le hm i0), Sx_eq hm i0]
  ring

theorem rr_ne {d n : ℕ} (m : Fin d → ℝ) {i0 i : Fin d} (h : i ≠ i0) :
    rr n m i0 i = fl n m i := by
  unfold rr; rw [if_neg h]

theorem rr_anti {d n : ℕ} {m : Fin d → ℝ} (hm : m ∈ orderedSimplex d) (i0 : Fin d)
    (h0 : ∀ i, i0 ≤ i) : Antitone (rr n m i0) := by
  intro i j hij
  by_cases hj : j = i0
  · have hi : i = i0 := le_antisymm (hj ▸ hij) (h0 i)
    rw [hi, hj]
  · rw [rr_ne m hj]
    by_cases hi : i = i0
    · subst hi
      have h1 := rr_i0 (n := n) hm i
      have h2 := T_nonneg (n := n) hm i
      have h3 := fl_le (n := n) hm j
      have h4 : (n : ℝ) * m j ≤ n * m i :=
        mul_le_mul_of_nonneg_left (hm.1 hij) (Nat.cast_nonneg _)
      have : (fl n m j : ℝ) ≤ rr n m i i := by linarith
      exact_mod_cast this
    · rw [rr_ne m hi]
      exact Nat.floor_le_floor (mul_le_mul_of_nonneg_left (hm.1 hij) (Nat.cast_nonneg _))

theorem rr_sum {d n : ℕ} {m : Fin d → ℝ} (hm : m ∈ orderedSimplex d) (i0 : Fin d) :
    ∑ i, rr n m i0 i = n := by
  have h : (∑ i, (rr n m i0 i : ℝ)) = n := by
    have e : ∀ i, (rr n m i0 i : ℝ) = if i = i0 then (n : ℝ) - Sx n m i0 else (fl n m i : ℝ) := by
      intro i
      unfold rr
      split_ifs
      · rw [Nat.cast_sub (Sx_le hm i0)]
      · rfl
    rw [Finset.sum_congr rfl (fun i _ => e i), sum_ite_split]
    have hS : (Sx n m i0 : ℝ) = 0 - fl n m i0 + ∑ i, (fl n m i : ℝ) := by
      unfold Sx; push_cast; rw [sum_ite_split]
    rw [hS]; ring
  exact_mod_cast h

theorem rr_close {d n : ℕ} (hd : 2 ≤ d) {m : Fin d → ℝ} (hm : m ∈ orderedSimplex d)
    (i0 i : Fin d) : |(rr n m i0 i : ℝ) - n * m i| ≤ (d : ℝ) - 1 := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  by_cases hi : i = i0
  · subst hi
    rw [rr_i0 hm, add_sub_cancel_left, abs_of_nonneg (T_nonneg hm i)]
    exact T_le m i
  · rw [rr_ne m hi, abs_le]
    constructor
    · linarith [lt_fl (n := n) m i]
    · linarith [fl_le (n := n) hm i]

theorem exists_round {d n : ℕ} (hd : 2 ≤ d) (hn : 0 < n) {m : Fin d → ℝ}
    (hm : m ∈ orderedSimplex d) :
    ∃ μ : Omega d n, ∀ i, |xOf μ i - m i| ≤ ((d : ℝ) - 1) / n := by
  let i0 : Fin d := ⟨0, by omega⟩
  have h0 : ∀ i, i0 ≤ i := fun i => Fin.mk_le_of_le_val (Nat.zero_le _)
  refine ⟨mkOmega (rr n m i0) (rr_anti hm i0 h0) (rr_sum hm i0), fun i => ?_⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have e : xOf (mkOmega (rr n m i0) (rr_anti hm i0 h0) (rr_sum hm i0)) i - m i =
      ((rr n m i0 i : ℝ) - n * m i) / n := by
    unfold xOf
    rw [rows_mkOmega]
    field_simp
  rw [e, abs_div, abs_of_pos hnR]
  exact div_le_div_of_nonneg_right (rr_close hd hm i0 i) hnR.le

/-! ### Continuity estimates -/

theorem negMulLog_tangent (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    Real.negMulLog a ≤ Real.negMulLog b + (b - a) * (Real.log b + 1) := by
  unfold Real.negMulLog
  rcases ha.eq_or_lt with h | h
  · subst h; simp; linarith
  · have hl := Real.log_le_sub_one_of_pos (div_pos hb h)
    rw [Real.log_div hb.ne' h.ne'] at hl
    have : a * (Real.log b - Real.log a) ≤ a * (b / a - 1) := mul_le_mul_of_nonneg_left hl h.le
    have e : a * (b / a - 1) = b - a := by field_simp
    rw [e] at this
    nlinarith

theorem negMulLog_close (N : ℝ) (hN : 1 ≤ N) (a c δ : ℝ) (ha : 0 ≤ a) (hc1 : 1 / N ≤ c)
    (hc2 : c ≤ 1) (hac : |a - c| ≤ δ) :
    Real.negMulLog a ≤ Real.negMulLog c + δ * (Real.log N + 1) := by
  have hN0 : 0 < N := by linarith
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc1
  have ht := negMulLog_tangent a c ha hc0
  have hlc : Real.log c ≤ 0 := Real.log_nonpos hc0.le hc2
  have hlc' : -Real.log N ≤ Real.log c := by
    have := Real.log_le_log (by positivity) hc1
    rwa [one_div, Real.log_inv] at this
  have hlN : 0 ≤ Real.log N := Real.log_nonneg hN
  have hL : |Real.log c + 1| ≤ Real.log N + 1 := by
    rw [abs_le]; constructor <;> linarith
  have : (c - a) * (Real.log c + 1) ≤ δ * (Real.log N + 1) := by
    calc (c - a) * (Real.log c + 1) ≤ |(c - a) * (Real.log c + 1)| := le_abs_self _
      _ = |a - c| * |Real.log c + 1| := by rw [abs_mul, abs_sub_comm]
      _ ≤ δ * (Real.log N + 1) :=
          mul_le_mul hac hL (abs_nonneg _) ((abs_nonneg _).trans hac)
  linarith

theorem negMulLog_coord (N : ℝ) (hN : 1 ≤ N) (a δ : ℝ) (k : ℕ) (hk : (k : ℝ) / N ≤ 1)
    (ha : 0 ≤ a) (hδ : 1 / N ≤ δ) (h : |a - k / N| ≤ δ) :
    Real.negMulLog a - Real.negMulLog (k / N) ≤ (Real.log N + 1) * (δ + 1 / N) := by
  have hN0 : 0 < N := by linarith
  have hlN : 0 ≤ Real.log N := Real.log_nonneg hN
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0
    simp only [Nat.cast_zero, zero_div, sub_zero, Real.negMulLog_zero] at h ⊢
    have h1 : |a - 1 / N| ≤ δ := by
      rw [abs_of_nonneg ha] at h
      rw [abs_le]; constructor <;> linarith [one_div_pos.mpr hN0]
    have h2 := negMulLog_close N hN a (1 / N) δ ha le_rfl
      (by rw [div_le_one hN0]; exact hN) h1
    have h3 : Real.negMulLog (1 / N) = Real.log N / N := by
      unfold Real.negMulLog; rw [one_div, Real.log_inv]; field_simp
    rw [h3] at h2
    have h4 : Real.log N / N ≤ (Real.log N + 1) * (1 / N) := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hN0.le
    nlinarith
  · have hk1 : 1 / N ≤ (k : ℝ) / N :=
      div_le_div_of_nonneg_right (by exact_mod_cast hk0) hN0.le
    have h2 := negMulLog_close N hN a (k / N) δ ha hk1 hk h
    have : 0 ≤ (Real.log N + 1) * (1 / N) := by positivity
    nlinarith

theorem entropy_diff {d n : ℕ} (hn : 1 ≤ n) {m : Fin d → ℝ} (hm : m ∈ orderedSimplex d)
    (μ : Omega d n) (δ : ℝ) (hδ : 1 / (n : ℝ) ≤ δ) (h : ∀ i, |xOf μ i - m i| ≤ δ) :
    entropy m - entropy (xOf μ) ≤ d * ((Real.log n + 1) * (δ + 1 / n)) := by
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx := xOf_mem (by omega) μ
  unfold entropy
  rw [← Finset.sum_sub_distrib]
  calc ∑ i, (Real.negMulLog (m i) - Real.negMulLog (xOf μ i))
      ≤ ∑ _i : Fin d, (Real.log n + 1) * (δ + 1 / n) := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine negMulLog_coord (n : ℝ) hN (m i) δ (rows μ i) (coord_le_one hx i) (hm.2.1 i) hδ ?_
        rw [abs_sub_comm]; exact h i
    _ = d * ((Real.log n + 1) * (δ + 1 / n)) := by simp

theorem quad_diff {d : ℕ} {m x : Fin d → ℝ} (hm : m ∈ orderedSimplex d)
    (hx : x ∈ orderedSimplex d) (δ : ℝ) (h : ∀ i, |x i - m i| ≤ δ) :
    ∑ i, m i ^ 2 - ∑ i, x i ^ 2 ≤ d * (2 * δ) := by
  rw [← Finset.sum_sub_distrib]
  calc ∑ i, (m i ^ 2 - x i ^ 2) ≤ ∑ _i : Fin d, 2 * δ := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 := coord_le_one hm i
        have h2 := coord_le_one hx i
        have h3 := hm.2.1 i
        have h4 := hx.2.1 i
        have h5 := h i
        rw [abs_le] at h5
        nlinarith
    _ = d * (2 * δ) := by simp

theorem main_bound {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) (β : ℝ) (hβ : 0 < β)
    {m : Fin d → ℝ} (hm : m ∈ orderedSimplex d) (μ : Omega d n)
    (hμ : ∀ i, |xOf μ i - m i| ≤ ((d : ℝ) - 1) / n) :
    Fβ β m - Fβ β (xOf μ) ≤ (d : ℝ) ^ 2 * (Real.log n + 1 + β) / n := by
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hδ : 1 / (n : ℝ) ≤ ((d : ℝ) - 1) / n := div_le_div_of_nonneg_right (by linarith) hN.le
  have he := entropy_diff (by omega) hm μ _ hδ hμ
  have hq := quad_diff hm (xOf_mem (by omega) μ) _ hμ
  have hq' := mul_le_mul_of_nonneg_left hq (show 0 ≤ β / 2 by positivity)
  have key : β / 2 * (d * (2 * (((d : ℝ) - 1) / n))) +
      d * ((Real.log n + 1) * (((d : ℝ) - 1) / n + 1 / n)) =
      (β * d * ((d : ℝ) - 1) + (d : ℝ) ^ 2 * (Real.log n + 1)) / n := by
    field_simp; ring
  have hle : (β * d * ((d : ℝ) - 1) + (d : ℝ) ^ 2 * (Real.log n + 1)) / n ≤
      (d : ℝ) ^ 2 * (Real.log n + 1 + β) / n := by
    apply div_le_div_of_nonneg_right _ hN.le
    nlinarith
  unfold Fβ
  nlinarith

theorem log_ge_half {n : ℕ} (hn : 2 ≤ n) : (1 : ℝ) / 2 ≤ Real.log n := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have := Real.log_le_log (by norm_num) h2
  have := Real.log_two_gt_d9
  linarith

theorem final_ineq {d n : ℕ} (hn : 2 ≤ n) (β : ℝ) (hβ : 0 < β) :
    (d : ℝ) ^ 2 * (Real.log n + 1 + β) / n ≤ (d : ℝ) ^ 2 * (3 + 2 * β) * Real.log n / n := by
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply div_le_div_of_nonneg_right _ hN.le
  have hl := log_ge_half hn
  have : (1 + β) * (2 * Real.log n - 1) ≥ 0 := mul_nonneg (by linarith) (by linarith)
  have hd2 : (0 : ℝ) ≤ (d : ℝ) ^ 2 := by positivity
  have : Real.log n + 1 + β ≤ (3 + 2 * β) * Real.log n := by nlinarith
  calc (d : ℝ) ^ 2 * (Real.log n + 1 + β) ≤ (d : ℝ) ^ 2 * ((3 + 2 * β) * Real.log n) :=
        mul_le_mul_of_nonneg_left this hd2
    _ = _ := by ring

end F0Aux

open MFInterchange F0Aux

theorem solution (d : ℕ) (hd : 2 ≤ d) (β : ℝ) (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      (∀ lam : Omega d n, Fβ β (xOf lam) ≤ F0 d β) ∧
      ∃ μ : Omega d n, F0 d β - C * Real.log n / n ≤ Fβ β (xOf μ) := by
  refine ⟨(d : ℝ) ^ 2 * (3 + 2 * β), ?_, fun n hn => ⟨fun lam => le_F0 β (xOf_mem (by omega) lam), ?_⟩⟩
  · have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    positivity
  · obtain ⟨m, hm, hFm⟩ := exists_max d (by omega) β
    obtain ⟨μ, hμ⟩ := exists_round (n := n) hd (by omega) hm
    refine ⟨μ, ?_⟩
    have h1 := main_bound hd hn β hβ hm μ hμ
    have h2 := final_ineq (d := d) hn β hβ
    rw [← hFm]
    linarith

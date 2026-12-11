-- Prove2me | solution 1 for MFInterchange.metastable_bottleneck
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T04:18:25.433626+00:00
-- url     : https://prove2.me/submissions/a071e1b9-9dc3-4375-8704-91e5f90abe28

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy
import Theorems.hex_e5.hex_d6.Thm_MFInterchange_lemma_C_5
import Theorems.hex_03.hex_76.Thm_MFInterchange_corollary_3_4
import Theorems.hex_2d.hex_31.Thm_MFInterchange_lemma_D_5
import Theorems.hex_d1.hex_43.Thm_MFInterchange_theorem_3_5
import Theorems.hex_8c.hex_11.Thm_MFInterchange_lemma_D_4

open Matrix Filter Topology

namespace MBAux
open MFInterchange

/-! ### Diagrams from row vectors, rounding, compactness (as in `F0_lattice_approx`) -/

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

/-! ### Strong concavity of the entropy -/

/-- Auxiliary function for the strong concavity of `negMulLog`. -/
noncomputable def hgap (a M t : ℝ) : ℝ :=
  Real.negMulLog a + (-Real.log a - 1) * (t - a) - (t - a) ^ 2 / (2 * M) - Real.negMulLog t

theorem hgap_cont (a M : ℝ) : Continuous (hgap a M) := by
  unfold hgap
  fun_prop

theorem hgap_deriv (a M t : ℝ) (ht : t ≠ 0) :
    HasDerivAt (hgap a M) (Real.log t - Real.log a - (t - a) / M) t := by
  have h1 : HasDerivAt (fun t : ℝ => (-Real.log a - 1) * (t - a)) (-Real.log a - 1) t := by
    simpa using ((hasDerivAt_id t).sub_const a).const_mul (-Real.log a - 1)
  have h2 : HasDerivAt (fun t : ℝ => (t - a) ^ 2 / (2 * M)) (2 * (t - a) / (2 * M)) t := by
    have := (((hasDerivAt_id t).sub_const a).pow 2).div_const (2 * M)
    simpa using this
  have h3 := Real.hasDerivAt_negMulLog ht
  have := ((h1.const_add (Real.negMulLog a)).sub h2).sub h3
  have e : -Real.log a - 1 - 2 * (t - a) / (2 * M) - (-Real.log t - 1) =
      Real.log t - Real.log a - (t - a) / M := by
    rw [mul_div_mul_left _ _ (two_ne_zero (α := ℝ))]
    ring
  rw [e] at this
  exact this

theorem hgap_self (a M : ℝ) : hgap a M a = 0 := by
  simp [hgap]

/-- Strong concavity of `negMulLog`: tangent bound with a quadratic correction. -/
theorem nml_bound (a b M : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (haM : a ≤ M) (hbM : b ≤ M) :
    Real.negMulLog b ≤
      Real.negMulLog a + (-Real.log a - 1) * (b - a) - (b - a) ^ 2 / (2 * M) := by
  have hM : 0 < M := lt_of_lt_of_le ha haM
  suffices h : 0 ≤ hgap a M b by unfold hgap at h; linarith
  rcases lt_trichotomy b a with hba | hba | hba
  · obtain ⟨η, ⟨hη1, hη2⟩, hη⟩ := exists_hasDerivAt_eq_slope (hgap a M) _ hba
      (hgap_cont a M).continuousOn
      (fun x hx => hgap_deriv a M x (ne_of_gt (lt_of_le_of_lt hb hx.1)))
    rw [hgap_self] at hη
    have hηpos : 0 < η := lt_of_le_of_lt hb hη1
    have hl : Real.log η - Real.log a ≤ (η - a) / a := by
      rw [← Real.log_div hηpos.ne' ha.ne']
      have := Real.log_le_sub_one_of_pos (div_pos hηpos ha)
      have e : η / a - 1 = (η - a) / a := by field_simp
      linarith
    have hl2 : (η - a) / a ≤ (η - a) / M := by
      rw [div_le_div_iff₀ ha hM]
      nlinarith
    have hneg : Real.log η - Real.log a - (η - a) / M ≤ 0 := by linarith
    rw [hη, div_nonpos_iff] at hneg
    rcases hneg with ⟨-, h⟩ | ⟨h, -⟩
    · linarith
    · linarith
  · subst hba; rw [hgap_self]
  · obtain ⟨η, ⟨hη1, hη2⟩, hη⟩ := exists_hasDerivAt_eq_slope (hgap a M) _ hba
      (hgap_cont a M).continuousOn
      (fun x hx => hgap_deriv a M x (ne_of_gt (lt_trans ha hx.1)))
    rw [hgap_self] at hη
    have hηpos : 0 < η := lt_trans ha hη1
    have hl : (η - a) / η ≤ Real.log η - Real.log a := by
      rw [← Real.log_div hηpos.ne' ha.ne']
      have := Real.one_sub_inv_le_log_of_pos (div_pos hηpos ha)
      have e : 1 - (η / a)⁻¹ = (η - a) / η := by field_simp
      linarith
    have hl2 : (η - a) / M ≤ (η - a) / η := by
      rw [div_le_div_iff₀ hM hηpos]
      nlinarith
    have hpos : 0 ≤ Real.log η - Real.log a - (η - a) / M := by linarith
    rw [hη] at hpos
    have hba' : 0 < b - a := by linarith
    simp only [sub_zero] at hpos
    have := (div_nonneg_iff.mp hpos)
    rcases this with ⟨h, -⟩ | ⟨-, h⟩
    · simpa using h
    · linarith

theorem term_bound (β ε a x : ℝ) (hε : 0 < ε) (ha : 0 < a) (hx : 0 ≤ x) (hxa : |x - a| ≤ ε) :
    β / 2 * x ^ 2 + Real.negMulLog x ≤ β / 2 * a ^ 2 + Real.negMulLog a +
      (β * a - Real.log a - 1) * (x - a) + (β / 2 - 1 / (2 * (a + ε))) * (x - a) ^ 2 := by
  have h := nml_bound a x (a + ε) ha hx (by linarith) (by linarith [(abs_le.mp hxa).2])
  have e : (x - a) ^ 2 / (2 * (a + ε)) = 1 / (2 * (a + ε)) * (x - a) ^ 2 := by ring
  rw [e] at h
  nlinarith

/-- Quadratic upper bound for `F_β` around a critical point `a` with positive coordinates. -/
theorem F_quad {d : ℕ} (β ε K : ℝ) (hε : 0 < ε) {a x : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = ∑ i, a i) (hK : ∀ i, β * a i - Real.log (a i) = K)
    (hclose : ∀ i, |x i - a i| ≤ ε) :
    Fβ β x ≤ Fβ β a + ∑ i, (β / 2 - 1 / (2 * (a i + ε))) * (x i - a i) ^ 2 := by
  have h1 : Fβ β x = ∑ i, (β / 2 * x i ^ 2 + Real.negMulLog (x i)) := by
    unfold Fβ entropy; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have h2 : Fβ β a = ∑ i, (β / 2 * a i ^ 2 + Real.negMulLog (a i)) := by
    unfold Fβ entropy; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have h3 : ∑ i, (β / 2 * x i ^ 2 + Real.negMulLog (x i)) ≤ ∑ i, ((β / 2 * a i ^ 2 +
      Real.negMulLog (a i)) + (K - 1) * (x i - a i) +
        (β / 2 - 1 / (2 * (a i + ε))) * (x i - a i) ^ 2) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have := term_bound β ε (a i) (x i) hε (ha i) (hx i) (hclose i)
    have hk := hK i
    have e : β * a i - Real.log (a i) - 1 = K - 1 := by linarith
    rw [e] at this
    exact this
  have h4 : ∑ i, (K - 1) * (x i - a i) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsum, sub_self, mul_zero]
  rw [h1, h2]
  calc _ ≤ _ := h3
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h4, add_zero]

theorem abs_le_norm {d : ℕ} (v : Fin d → ℝ) (i : Fin d) : |v i| ≤ ‖v‖ := by
  have := norm_le_pi_norm v i
  rwa [Real.norm_eq_abs] at this

theorem norm_sq_le {d : ℕ} (v : Fin d → ℝ) (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ i, v i ^ 2 ≤ B) :
    ‖v‖ ^ 2 ≤ B := by
  have h : ‖v‖ ≤ Real.sqrt B := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hB i)
  calc ‖v‖ ^ 2 ≤ Real.sqrt B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = B := Real.sq_sqrt hB0

theorem sum_sq_ge {d : ℕ} (v : Fin d → ℝ) : ‖v‖ ^ 2 ≤ ∑ i, v i ^ 2 :=
  norm_sq_le v _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (fun i => Finset.single_le_sum (f := fun i => v i ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i))

theorem unif_sum (d : ℕ) (hd : 1 ≤ d) : ∑ i : Fin d, unif d i = 1 := by
  have : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  simp [unif, this]

theorem unif_mem (d : ℕ) (hd : 1 ≤ d) : unif d ∈ orderedSimplex d :=
  ⟨fun i j _ => le_rfl, fun i => by unfold unif; positivity, unif_sum d hd⟩

theorem decay_of_quad {d : ℕ} (β : ℝ) (a : Fin d → ℝ) (ε κ : ℝ)
    (hq : ∀ x ∈ orderedSimplex d, ‖x - a‖ ≤ ε →
      Fβ β x ≤ Fβ β a + ∑ i, (β / 2 - 1 / (2 * (a i + ε))) * (x i - a i) ^ 2)
    (hQ : ∀ v : Fin d → ℝ, ∑ i, v i = 0 →
      ∑ i, (β / 2 - 1 / (2 * (a i + ε))) * v i ^ 2 ≤ -κ * ‖v‖ ^ 2)
    (ha : ∑ i, a i = 1) :
    ∀ x ∈ orderedSimplex d, ‖x - a‖ ≤ ε → Fβ β x ≤ Fβ β a - κ * ‖x - a‖ ^ 2 := by
  intro x hx hxa
  have h1 := hq x hx hxa
  have h2 := hQ (x - a) (by simp [Finset.sum_sub_distrib, hx.2.2, ha])
  simp only [Pi.sub_apply] at h2
  linarith

theorem quad_of_close {d : ℕ} (β ε K : ℝ) (hε : 0 < ε) (a : Fin d → ℝ) (ha : ∀ i, 0 < a i)
    (ha1 : ∑ i, a i = 1) (hK : ∀ i, β * a i - Real.log (a i) = K) :
    ∀ x ∈ orderedSimplex d, ‖x - a‖ ≤ ε →
      Fβ β x ≤ Fβ β a + ∑ i, (β / 2 - 1 / (2 * (a i + ε))) * (x i - a i) ^ 2 := by
  intro x hx hxa
  refine F_quad β ε K hε ha hx.2.1 (by rw [hx.2.2, ha1]) hK fun i => ?_
  have := abs_le_norm (x - a) i
  simp only [Pi.sub_apply] at this
  linarith

theorem unif_decay (d : ℕ) (hd : 1 ≤ d) (β : ℝ) (hβ : 0 < β) (hβd : β < d) :
    ∃ ε κ : ℝ, 0 < ε ∧ 0 < κ ∧ ∀ x ∈ orderedSimplex d, ‖x - unif d‖ ≤ ε →
      Fβ β x ≤ Fβ β (unif d) - κ * ‖x - unif d‖ ^ 2 := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hlt : 1 / (d : ℝ) < 1 / β := one_div_lt_one_div_of_lt hβ hβd
  set ε : ℝ := (1 / β - 1 / d) / 2 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  have hp : 0 < 1 / (d : ℝ) + ε := by positivity
  have hb : β * (1 / (d : ℝ) + ε) < 1 := by
    have : 1 / (d : ℝ) + ε < 1 / β := by rw [hεdef]; linarith
    have := mul_lt_mul_of_pos_left this hβ
    rwa [mul_one_div_cancel hβ.ne'] at this
  set κ : ℝ := 1 / (2 * (1 / (d : ℝ) + ε)) - β / 2 with hκdef
  have hκ : 0 < κ := by
    rw [hκdef, sub_pos, lt_div_iff₀ (by positivity)]
    nlinarith
  refine ⟨ε, κ, hε, hκ, decay_of_quad β (unif d) ε κ
    (quad_of_close β ε (β / d - Real.log (1 / d)) hε (unif d) (fun i => by unfold unif; positivity)
      (unif_sum d hd) (fun i => by simp [unif, div_eq_mul_inv])) ?_ (unif_sum d hd)⟩
  intro v _
  have e : ∀ i, (β / 2 - 1 / (2 * (unif d i + ε))) * v i ^ 2 = -κ * v i ^ 2 := by
    intro i; simp only [unif, hκdef]; ring
  rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.mul_sum]
  have := sum_sq_ge v
  nlinarith

theorem quad_form_aux (D' c₁ c w u : ℝ) (hD1 : 1 ≤ D') (hc : c < 0) (hD : D' * c₁ + c < 0)
    (hu : 0 ≤ u) (hw0 : 0 ≤ w) (hw : w ≤ D' * u) (N : ℝ) (hN : N ≤ D' * u) :
    c₁ * w + c * u ≤ -(min (-(D' * c₁ + c)) (-c) / D') * N := by
  have hm1 : min (-(D' * c₁ + c)) (-c) ≤ -(D' * c₁ + c) := min_le_left _ _
  have hm2 : min (-(D' * c₁ + c)) (-c) ≤ -c := min_le_right _ _
  have hm0 : 0 < min (-(D' * c₁ + c)) (-c) := lt_min (by linarith) (by linarith)
  have hD0 : 0 < D' := by linarith
  have key : c₁ * w + c * u ≤ -(min (-(D' * c₁ + c)) (-c)) * u := by
    rcases le_or_gt 0 c₁ with h | h
    · nlinarith
    · nlinarith
  have h2 : min (-(D' * c₁ + c)) (-c) / D' * N ≤ min (-(D' * c₁ + c)) (-c) * u := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hD0]
    nlinarith
  linarith

theorem quad_form (d : ℕ) (hd : 2 ≤ d) (c₁ c : ℝ) (hc : c < 0)
    (hD : ((d : ℝ) - 1) * c₁ + c < 0) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ v : Fin d → ℝ, ∑ i, v i = 0 →
      ∑ i : Fin d, (if (i : ℕ) = 0 then c₁ else c) * v i ^ 2 ≤ -κ * ‖v‖ ^ 2 := by
  have hD1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  refine ⟨min (-(((d : ℝ) - 1) * c₁ + c)) (-c) / ((d : ℝ) - 1),
    div_pos (lt_min (by linarith) (by linarith)) (by linarith), fun v hv => ?_⟩
  set i0 : Fin d := ⟨0, by omega⟩ with hi0
  have hne : ∀ i ∈ Finset.univ.erase i0, ¬ ((i : ℕ) = 0) := by
    intro i hi h
    exact (Finset.mem_erase.mp hi).1 (Fin.ext h)
  have hsplit : ∀ f : Fin d → ℝ, ∑ i, f i = f i0 + ∑ i ∈ Finset.univ.erase i0, f i :=
    fun f => (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
  set u := ∑ i ∈ Finset.univ.erase i0, v i ^ 2 with hudef
  have hcard : ((Finset.univ.erase i0).card : ℝ) = (d : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega)]
    simp
  have hv0 : v i0 = -∑ i ∈ Finset.univ.erase i0, v i := by
    rw [hsplit] at hv; linarith
  have hw : v i0 ^ 2 ≤ ((d : ℝ) - 1) * u := by
    rw [hv0, neg_sq, ← hcard]
    exact sq_sum_le_card_mul_sum_sq
  have hu : 0 ≤ u := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hN : ‖v‖ ^ 2 ≤ ((d : ℝ) - 1) * u := by
    refine norm_sq_le v _ (by positivity) fun i => ?_
    by_cases h : i = i0
    · rw [h]; exact hw
    · have : v i ^ 2 ≤ u := Finset.single_le_sum (f := fun i => v i ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)
      nlinarith
  have hQ : ∑ i : Fin d, (if (i : ℕ) = 0 then c₁ else c) * v i ^ 2 = c₁ * v i0 ^ 2 + c * u := by
    rw [hsplit, hudef, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [if_neg (hne i hi)]
  rw [hQ]
  exact quad_form_aux _ c₁ c _ u hD1 hc hD hu (sq_nonneg _) hw _ hN

/-! ### The curve `x_r` and the spinodal function -/

/-- `χ(r) = (r−1)(r+d−1)/r − d log r`; `β_d'(r) = χ(r)/(r−1)²`. -/
noncomputable def chi (d : ℕ) (r : ℝ) : ℝ := (r - 1) * (r + d - 1) / r - d * Real.log r

theorem chi_one (d : ℕ) : chi d 1 = 0 := by simp [chi]

theorem chi_deriv (d : ℕ) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (chi d) ((r - 1) * (r - (d - 1)) / r ^ 2) r := by
  have ha := (hasDerivAt_id r).sub_const 1
  have hb := ((hasDerivAt_id r).add_const (d : ℝ)).sub_const 1
  have h2 := ((ha.mul hb).div (hasDerivAt_id r) hr.ne').sub
    ((Real.hasDerivAt_log hr.ne').const_mul (d : ℝ))
  unfold chi
  refine h2.congr_deriv ?_
  simp only [id, Pi.mul_apply]
  field_simp
  ring

theorem βd_deriv (d : ℕ) (r : ℝ) (hr : 1 < r) :
    HasDerivAt (βd d) (chi d r / (r - 1) ^ 2) r := by
  have hr0 : r - 1 ≠ 0 := by linarith
  have h1 : HasDerivAt (fun r : ℝ => r + d - 1) 1 r := by
    simpa using ((hasDerivAt_id r).add_const (d : ℝ)).sub_const 1
  have h2 : HasDerivAt (fun r : ℝ => r - 1) 1 r := by
    simpa using (hasDerivAt_id r).sub_const 1
  have h3 := (h1.div h2 hr0).mul (Real.hasDerivAt_log (show r ≠ 0 by linarith))
  unfold βd
  refine h3.congr_deriv ?_
  unfold chi
  have : r ≠ 0 := by linarith
  simp only [Pi.div_apply]
  field_simp
  ring

theorem chi_contOn (d : ℕ) (a b : ℝ) (ha : 0 < a) : ContinuousOn (chi d) (Set.Icc a b) :=
  fun x hx => (chi_deriv d x (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt

theorem βd_contOn (d : ℕ) (a b : ℝ) (ha : 1 < a) : ContinuousOn (βd d) (Set.Icc a b) :=
  fun x hx => (βd_deriv d x (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt

theorem chi_pos_mono (d : ℕ) (hd : 2 ≤ d) (ξ t : ℝ) (h1 : 1 < ξ) (h2 : ξ < t)
    (hξ : 0 < chi d ξ) : 0 < chi d t := by
  by_cases hc : ξ ≤ (d : ℝ) - 1
  · exfalso
    obtain ⟨η, ⟨hη1, hη2⟩, hη⟩ := exists_hasDerivAt_eq_slope (chi d) _ h1
      (chi_contOn d 1 ξ one_pos) (fun x hx => chi_deriv d x (by linarith [hx.1]))
    rw [chi_one, sub_zero] at hη
    have hpos : 0 < chi d ξ / (ξ - 1) := div_pos hξ (by linarith)
    have hneg : (η - 1) * (η - (d - 1)) / η ^ 2 < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by positivity)
    linarith
  · rw [not_le] at hc
    have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    obtain ⟨η, ⟨hη1, hη2⟩, hη⟩ := exists_hasDerivAt_eq_slope (chi d) _ h2
      (chi_contOn d ξ t (by linarith)) (fun x hx => chi_deriv d x (by linarith [hx.1]))
    have hpos : 0 < (η - 1) * (η - (d - 1)) / η ^ 2 :=
      div_pos (mul_pos (by linarith) (by linarith)) (by nlinarith)
    rw [hη] at hpos
    have := (div_pos_iff_of_pos_right (show 0 < t - ξ by linarith)).mp hpos
    linarith

theorem βd_nonneg (d : ℕ) (r : ℝ) (hr : 1 < r) : 0 ≤ βd d r := by
  unfold βd
  have : 0 ≤ Real.log r := Real.log_nonneg hr.le
  have h2 : 0 ≤ (r + d - 1) / (r - 1) :=
    div_nonneg (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
                   linarith) (by linarith)
  exact mul_nonneg h2 this

theorem βmin_nonneg (d : ℕ) : 0 ≤ βmin d := by
  unfold βmin
  apply Real.sInf_nonneg
  rintro _ ⟨r, hr, rfl⟩
  exact βd_nonneg d r hr

theorem βd_large (d : ℕ) (β R : ℝ) (hβ : 0 < β) (hR : Real.exp β ≤ R) (hR1 : 1 < R) :
    β ≤ βd d R := by
  unfold βd
  have hl : β ≤ Real.log R := (Real.le_log_iff_exp_le (by linarith)).mpr hR
  have hq : 1 ≤ (R + d - 1) / (R - 1) := by
    rw [one_le_div (by linarith)]
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  nlinarith

theorem exists_root (d : ℕ) (hd : 3 ≤ d) (β : ℝ) (h₁ : βmin d < β) :
    ∃ r : ℝ, 1 < r ∧ βd d r = β ∧ 0 < chi d r := by
  have hβ : 0 < β := lt_of_le_of_lt (βmin_nonneg d) h₁
  obtain ⟨_, ⟨r₀, hr₀, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt ((Set.nonempty_Ioi (a := (1 : ℝ))).image (βd d)) h₁
  have hr₀ : (1 : ℝ) < r₀ := hr₀
  set R : ℝ := max r₀ (Real.exp β) + 1 with hR
  have hR1 : r₀ < R := by rw [hR]; linarith [le_max_left r₀ (Real.exp β)]
  have hR2 : Real.exp β ≤ R := by rw [hR]; linarith [le_max_right r₀ (Real.exp β)]
  have hβR := βd_large d β R hβ hR2 (by linarith)
  obtain ⟨r, ⟨hr1, hr2⟩, hrβ⟩ := intermediate_value_Icc hR1.le (βd_contOn d r₀ R hr₀)
    ⟨hlt.le, hβR⟩
  have hrr : r₀ < r := by
    rcases eq_or_lt_of_le hr1 with h | h
    · subst h; linarith
    · exact h
  obtain ⟨ξ, ⟨hξ1, hξ2⟩, hξ⟩ := exists_hasDerivAt_eq_slope (βd d) _ hrr
    (βd_contOn d r₀ r hr₀) (fun x hx => βd_deriv d x (by linarith [hx.1]))
  have hpos : 0 < chi d ξ / (ξ - 1) ^ 2 := by
    rw [hξ, hrβ]; exact div_pos (by linarith) (by linarith)
  have hχ : 0 < chi d ξ := (div_pos_iff_of_pos_right (by nlinarith)).mp hpos
  exact ⟨r, by linarith, hrβ, chi_pos_mono d (by omega) ξ r (by linarith) hξ2 hχ⟩

theorem sum_ite0 (d : ℕ) (hd : 1 ≤ d) (A B : ℝ) :
    ∑ i : Fin d, (if (i : ℕ) = 0 then A else B) = A + ((d : ℝ) - 1) * B := by
  set i0 : Fin d := ⟨0, by omega⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  have h : ∀ i ∈ Finset.univ.erase i0, (if (i : ℕ) = 0 then A else B) = B := by
    intro i hi
    rw [if_neg]
    intro h
    exact (Finset.mem_erase.mp hi).1 (Fin.ext h)
  have h0 : (if ((i0 : Fin d) : ℕ) = 0 then A else B) = A := if_pos rfl
  rw [h0, Finset.sum_congr rfl h, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hd]
  simp

theorem xr_pos (d : ℕ) (r : ℝ) (hr : 1 < r) (i : Fin d) : 0 < xr d r i := by
  have hs : 0 < r + d - 1 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  unfold xr; split_ifs
  · exact div_pos (by linarith) hs
  · exact div_pos one_pos hs

theorem xr_sum (d : ℕ) (hd : 1 ≤ d) (r : ℝ) (hr : 1 < r) : ∑ i, xr d r i = 1 := by
  have hs : 0 < r + d - 1 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  unfold xr
  rw [sum_ite0 d hd]
  field_simp
  ring

theorem xr_mem (d : ℕ) (hd : 1 ≤ d) (r : ℝ) (hr : 1 < r) : xr d r ∈ orderedSimplex d := by
  refine ⟨fun i j hij => ?_, fun i => (xr_pos d r hr i).le, xr_sum d hd r hr⟩
  have hs : 0 < r + d - 1 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have hij' : (i : ℕ) ≤ j := hij
  unfold xr
  split_ifs with h1 h2 h2
  · exact le_rfl
  · omega
  · exact div_le_div_of_nonneg_right (by linarith) hs.le
  · exact le_rfl

theorem xr_crit (d : ℕ) (β r : ℝ) (hr : 1 < r) (hβ : βd d r = β) (i : Fin d) :
    β * xr d r i - Real.log (xr d r i) = β / (r + d - 1) + Real.log (r + d - 1) := by
  have hs : 0 < r + d - 1 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have e1 : β * (r - 1) = (r + d - 1) * Real.log r := by
    rw [← hβ]; unfold βd; field_simp [show r - 1 ≠ 0 by linarith]
  unfold xr
  split_ifs
  · rw [Real.log_div (by linarith) hs.ne']
    field_simp
    linarith
  · rw [one_div, Real.log_inv]
    ring

theorem xr_ne_unif (d : ℕ) (hd : 2 ≤ d) (r : ℝ) (hr : 1 < r) : xr d r ≠ unif d := by
  intro h
  have h0 := congrFun h ⟨0, by omega⟩
  simp only [xr, unif, if_true] at h0
  have hs : 0 < r + d - 1 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [div_eq_div_iff hs.ne' hd0.ne'] at h0
  nlinarith

theorem coef_cont (β p : ℝ) (hp : 0 < p) :
    ContinuousAt (fun ε : ℝ => β / 2 - 1 / (2 * (p + ε))) 0 :=
  continuousAt_const.sub (continuousAt_const.div (by fun_prop)
    (by rw [add_zero]; exact (mul_pos two_pos hp).ne'))

theorem exists_eps (D β p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (h1 : D * (β / 2 - 1 / (2 * (p + 0))) + (β / 2 - 1 / (2 * (q + 0))) < 0)
    (h2 : β / 2 - 1 / (2 * (q + 0)) < 0) :
    ∃ ε : ℝ, 0 < ε ∧ D * (β / 2 - 1 / (2 * (p + ε))) + (β / 2 - 1 / (2 * (q + ε))) < 0 ∧
      β / 2 - 1 / (2 * (q + ε)) < 0 := by
  have hf : ContinuousAt (fun ε : ℝ => D * (β / 2 - 1 / (2 * (p + ε))) +
      (β / 2 - 1 / (2 * (q + ε)))) 0 :=
    (continuousAt_const.mul (coef_cont β p hp)).add (coef_cont β q hq)
  have hS := Filter.inter_mem (hf.preimage_mem_nhds (Iio_mem_nhds h1))
    ((coef_cont β q hq).preimage_mem_nhds (Iio_mem_nhds h2))
  obtain ⟨t, ht, hball⟩ := Metric.mem_nhds_iff.mp hS
  have hmem : t / 2 ∈ Metric.ball (0 : ℝ) t := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  obtain ⟨ha, hb⟩ := hball hmem
  exact ⟨t / 2, by linarith, ha, hb⟩

theorem xr_nondeg (d : ℕ) (β r : ℝ) (hr : 1 < r) (hβ : βd d r = β) (hχ : 0 < chi d r) :
    ((d : ℝ) - 1) * (β / 2 - 1 / (2 * (r / (r + d - 1) + 0))) +
      (β / 2 - 1 / (2 * (1 / (r + d - 1) + 0))) < 0 := by
  set s : ℝ := r + d - 1 with hsdef
  have hs : 0 < s := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    rw [hsdef]; linarith
  have e1 : β * (r - 1) = s * Real.log r := by
    rw [← hβ, hsdef]; unfold βd; field_simp [show r - 1 ≠ 0 by linarith]
  have e2 : (d : ℝ) * r * Real.log r < (r - 1) * s := by
    unfold chi at hχ
    rw [sub_pos, lt_div_iff₀ (by linarith)] at hχ
    rw [hsdef]
    linarith
  have e3 : (β * r * d) * (r - 1) < (s * s) * (r - 1) := by
    have e1' : β * r * d * (r - 1) = s * (d * r * Real.log r) := by
      linear_combination (r * d) * e1
    have := mul_lt_mul_of_pos_left e2 hs
    rw [e1']
    linarith
  have e4 : β * r * d < s * s := lt_of_mul_lt_mul_right e3 (by linarith)
  rw [add_zero, add_zero]
  have hr0 : 0 < r := by linarith
  rw [show 1 / (2 * (r / s)) = s / (2 * r) by field_simp,
    show 1 / (2 * (1 / s)) = s / 2 by field_simp]
  rw [← sub_neg, show ((d : ℝ) - 1) * (β / 2 - s / (2 * r)) + (β / 2 - s / 2) - 0 =
    (β * r * d - s * s) / (2 * r) by rw [hsdef]; field_simp; ring]
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

theorem βd_lt_s (d : ℕ) (β r : ℝ) (hr : 1 < r) (hβ : βd d r = β) : β < r + d - 1 := by
  have hs : 0 < r + d - 1 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have e1 : β * (r - 1) = (r + d - 1) * Real.log r := by
    rw [← hβ]; unfold βd; field_simp [show r - 1 ≠ 0 by linarith]
  have hL : Real.log r < r - 1 := Real.log_lt_sub_one_of_pos (by linarith) (by linarith)
  have : β * (r - 1) < (r + d - 1) * (r - 1) := by
    rw [e1]; exact mul_lt_mul_of_pos_left hL hs
  exact lt_of_mul_lt_mul_right this (by linarith)

theorem xr_decay (d : ℕ) (hd : 3 ≤ d) (β r : ℝ) (hr : 1 < r) (hβ : βd d r = β)
    (hχ : 0 < chi d r) :
    ∃ ε κ : ℝ, 0 < ε ∧ 0 < κ ∧ ∀ x ∈ orderedSimplex d, ‖x - xr d r‖ ≤ ε →
      Fβ β x ≤ Fβ β (xr d r) - κ * ‖x - xr d r‖ ^ 2 := by
  have hs : 0 < r + d - 1 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have h2 : β / 2 - 1 / (2 * (1 / (r + d - 1) + 0)) < 0 := by
    rw [add_zero, show 1 / (2 * (1 / (r + d - 1))) = (r + d - 1) / 2 by field_simp]
    linarith [βd_lt_s d β r hr hβ]
  obtain ⟨ε, hε, hD, hc⟩ := exists_eps ((d : ℝ) - 1) β (r / (r + d - 1)) (1 / (r + d - 1))
    (div_pos (by linarith) hs) (div_pos one_pos hs) (xr_nondeg d β r hr hβ hχ) h2
  obtain ⟨κ, hκ, hQ⟩ := quad_form d (by omega) _ _ hc hD
  refine ⟨ε, κ, hε, hκ, decay_of_quad β (xr d r) ε κ
    (quad_of_close β ε _ hε (xr d r) (xr_pos d r hr) (xr_sum d (by omega) r hr)
      (xr_crit d β r hr hβ)) ?_ (xr_sum d (by omega) r hr)⟩
  intro v hv
  have e : ∀ i : Fin d, (β / 2 - 1 / (2 * (xr d r i + ε))) * v i ^ 2 =
      (if (i : ℕ) = 0 then β / 2 - 1 / (2 * (r / (r + d - 1) + ε))
        else β / 2 - 1 / (2 * (1 / (r + d - 1) + ε))) * v i ^ 2 := by
    intro i; unfold xr; split_ifs <;> rfl
  rw [Finset.sum_congr rfl fun i _ => e i]
  exact hQ v hv

/-- From quadratic decay at `a` and a global maximizer `m₂ ≠ a`, get the separated annulus. -/
theorem annulus_of_decay {d : ℕ} (β : ℝ) (a m₂ : Fin d → ℝ) (hne : m₂ ≠ a) (ε κ : ℝ)
    (hε : 0 < ε) (hκ : 0 < κ)
    (hdec : ∀ x ∈ orderedSimplex d, ‖x - a‖ ≤ ε → Fβ β x ≤ Fβ β a - κ * ‖x - a‖ ^ 2) :
    ∃ ρ δ : ℝ, 0 < ρ ∧ 0 < δ ∧ 2 * ρ ≤ ‖m₂ - a‖ ∧ ∀ x ∈ orderedSimplex d,
      ρ / 2 ≤ ‖x - a‖ → ‖x - a‖ ≤ ρ → Fβ β x ≤ Fβ β a - δ := by
  have hpos : 0 < ‖m₂ - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  set ρ : ℝ := min ε (‖m₂ - a‖ / 2) with hρ
  have hρ0 : 0 < ρ := lt_min hε (by linarith)
  have hρε : ρ ≤ ε := min_le_left _ _
  have hρm : ρ ≤ ‖m₂ - a‖ / 2 := min_le_right _ _
  refine ⟨ρ, κ * (ρ / 2) ^ 2, hρ0, by positivity, by linarith, fun x hx h1 h2 => ?_⟩
  have := hdec x hx (le_trans h2 hρε)
  have h3 : (ρ / 2) ^ 2 ≤ ‖x - a‖ ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  nlinarith

/-- **Continuum input.** Two separated "basins": a strict local maximizer `m₁` of `F_β` on `Δ↓_d`
(with an annulus on which `F_β` is smaller by `δ`) and a global maximizer `m₂` outside the ball. -/
theorem continuum (d : ℕ) (hd : 3 ≤ d) (β : ℝ) (h₁ : βmin d < β) (h₂ : β < d) :
    ∃ m₁ ∈ orderedSimplex d, ∃ m₂ ∈ orderedSimplex d, ∃ ρ δ : ℝ, 0 < ρ ∧ 0 < δ ∧
      Fβ β m₂ = F0 d β ∧ 2 * ρ ≤ ‖m₂ - m₁‖ ∧ ∀ x ∈ orderedSimplex d,
        ρ / 2 ≤ ‖x - m₁‖ → ‖x - m₁‖ ≤ ρ → Fβ β x ≤ Fβ β m₁ - δ := by
  have hβ : 0 < β := lt_of_le_of_lt (βmin_nonneg d) h₁
  by_cases hu : Fβ β (unif d) = F0 d β
  · obtain ⟨r, hr, hrβ, hχ⟩ := exists_root d hd β h₁
    obtain ⟨ε, κ, hε, hκ, hdec⟩ := xr_decay d hd β r hr hrβ hχ
    obtain ⟨ρ, δ, hρ, hδ, hsep, hann⟩ := annulus_of_decay β (xr d r) (unif d)
      (xr_ne_unif d (by omega) r hr).symm ε κ hε hκ hdec
    exact ⟨xr d r, xr_mem d (by omega) r hr, unif d, unif_mem d (by omega), ρ, δ, hρ, hδ, hu,
      hsep, hann⟩
  · obtain ⟨m, hm, hmF⟩ := exists_max d (by omega) β
    obtain ⟨ε, κ, hε, hκ, hdec⟩ := unif_decay d (by omega) β hβ h₂
    have hne : m ≠ unif d := by
      intro h; rw [h] at hmF; exact hu hmF
    obtain ⟨ρ, δ, hρ, hδ, hsep, hann⟩ := annulus_of_decay β (unif d) m hne ε κ hε hκ hdec
    exact ⟨unif d, unif_mem d (by omega), m, hm, ρ, δ, hρ, hδ, hmF, hsep, hann⟩

/-! ### Adjacent diagrams are close -/

theorem rowLen_mono {μ ν : YoungDiagram} (h : μ ≤ ν) (i : ℕ) : μ.rowLen i ≤ ν.rowLen i := by
  rw [YoungDiagram.rowLen_eq_card, YoungDiagram.rowLen_eq_card]
  apply Finset.card_le_card
  intro c hc
  rw [YoungDiagram.mem_row_iff] at hc ⊢
  exact ⟨YoungDiagram.cells_subset_iff.mpr h hc.1, hc.2⟩

theorem removal_diff {d n : ℕ} (hn : 1 ≤ n) (ν : Omega d (n - 1)) (lam : Omega d n)
    (h : IsRemoval ν lam) (i : Fin d) :
    0 ≤ (rows lam i : ℝ) - rows ν i ∧ (rows lam i : ℝ) - rows ν i ≤ 1 := by
  have hle : ∀ j, (rows ν j : ℝ) ≤ rows lam j := fun j => by
    exact_mod_cast rowLen_mono h j
  have hs : ∑ j, ((rows lam j : ℝ) - rows ν j) = 1 := by
    rw [Finset.sum_sub_distrib, sum_rows, sum_rows, Nat.cast_sub hn]
    ring
  refine ⟨by linarith [hle i], ?_⟩
  rw [← hs]
  exact Finset.single_le_sum (f := fun j => (rows lam j : ℝ) - rows ν j)
    (fun j _ => by linarith [hle j]) (Finset.mem_univ i)

theorem adj_rows {d n : ℕ} (hn : 1 ≤ n) (lam μ : Omega d n) (h : Adj lam μ) (i : Fin d) :
    |(rows lam i : ℝ) - rows μ i| ≤ 1 := by
  obtain ⟨ν, h1, h2⟩ := h
  obtain ⟨a1, a2⟩ := removal_diff hn ν lam h1 i
  obtain ⟨b1, b2⟩ := removal_diff hn ν μ h2 i
  rw [abs_le]
  constructor <;> linarith

theorem adj_close {d n : ℕ} (hn : 1 ≤ n) (lam μ : Omega d n) (h : Adj lam μ) :
    ‖xOf lam - xOf μ‖ ≤ 1 / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  unfold xOf
  rw [← sub_div, abs_div, abs_of_pos hnR]
  exact div_le_div_of_nonneg_right (adj_rows hn lam μ h i) hnR.le

theorem round_norm {d n : ℕ} (hd : 2 ≤ d) (hn : 0 < n) {m : Fin d → ℝ}
    (hm : m ∈ orderedSimplex d) :
    ∃ μ : Omega d n, ‖xOf μ - m‖ ≤ (d : ℝ) / n := by
  obtain ⟨μ, hμ⟩ := exists_round (n := n) hd hn hm
  refine ⟨μ, (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_⟩
  rw [Pi.sub_apply, Real.norm_eq_abs]
  refine le_trans (hμ i) (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

/-! ### The flow bound -/

theorem term_le {d n : ℕ} (hd : 3 ≤ d) (hnd : d ≤ n) (G : GellMann d) (β : ℝ) (hβ : 0 < β)
    (S : Finset (Omega d n)) (P : ℝ) (hP0 : 0 ≤ P)
    (hP : ∀ lam ∈ S, ∀ μ ∉ S, Adj lam μ → piβ β lam ≤ P) (lam μ : Omega d n)
    (hl : lam ∈ S) (hm : μ ∈ Sᶜ) : piβ β lam * (chain G β n lam μ).re ≤ n * P := by
  have hn2 : 2 ≤ n := by omega
  have hm' : μ ∉ S := Finset.mem_compl.mp hm
  have hne : lam ≠ μ := fun h => hm' (h ▸ hl)
  obtain ⟨-, -, -, -, hpos, -, -⟩ := corollary_3_4 d n (by omega) hn2 G β hβ
  by_cases hadj : Adj lam μ
  · obtain ⟨hlo, hhi⟩ := lemma_D_5 d hd G β hβ n hnd lam μ hne hadj
    have hlo' : 0 ≤ (chain G β n lam μ).re := le_trans (by positivity) hlo
    calc piβ β lam * (chain G β n lam μ).re ≤ P * n :=
          mul_le_mul (hP lam hl μ hm' hadj) hhi hlo' hP0
      _ = n * P := mul_comm _ _
  · have h0 : chain G β n lam μ = 0 :=
      (theorem_3_5 d n (by omega) hn2 G (DaviesMFHeis.metropolis β)).2.2.1 lam μ hne hadj
    rw [h0, Complex.zero_re, mul_zero]
    positivity

theorem flow_le {d n : ℕ} (hd : 3 ≤ d) (hnd : d ≤ n) (G : GellMann d) (β : ℝ) (hβ : 0 < β)
    (S : Finset (Omega d n)) (P : ℝ) (hP0 : 0 ≤ P)
    (hP : ∀ lam ∈ S, ∀ μ ∉ S, Adj lam μ → piβ β lam ≤ P) :
    (∑ lam ∈ S, ∑ μ ∈ Sᶜ, piβ β lam * (chain G β n lam μ).re) ≤
      ((n : ℝ) + 1) ^ (2 * (d - 1)) * (n * P) := by
  have hcard : (Fintype.card (Omega d n) : ℝ) ≤ ((n : ℝ) + 1) ^ (d - 1) := by
    exact_mod_cast (lemma_D_4 d n hd (by omega)).1
  have h1 : (∑ lam ∈ S, ∑ μ ∈ Sᶜ, piβ β lam * (chain G β n lam μ).re) ≤
      ∑ _lam ∈ S, ∑ _μ ∈ Sᶜ, (n : ℝ) * P :=
    Finset.sum_le_sum fun lam hl => Finset.sum_le_sum fun μ hm =>
      term_le hd hnd G β hβ S P hP0 hP lam μ hl hm
  have hnP : 0 ≤ (n : ℝ) * P := by positivity
  have hS : (S.card : ℝ) ≤ Fintype.card (Omega d n) := by exact_mod_cast S.card_le_univ
  have hSc : (Sᶜ.card : ℝ) ≤ Fintype.card (Omega d n) := by exact_mod_cast Sᶜ.card_le_univ
  rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at h1
  have hc0 : (0 : ℝ) ≤ Fintype.card (Omega d n) := Nat.cast_nonneg _
  calc _ ≤ _ := h1
    _ ≤ (Fintype.card (Omega d n) : ℝ) * (Fintype.card (Omega d n) * (n * P)) := by
        apply mul_le_mul hS _ (by positivity) hc0
        exact mul_le_mul_of_nonneg_right hSc hnP
    _ ≤ ((n : ℝ) + 1) ^ (d - 1) * (((n : ℝ) + 1) ^ (d - 1) * (n * P)) := by
        apply mul_le_mul hcard _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hcard hnP
    _ = ((n : ℝ) + 1) ^ (2 * (d - 1)) * (n * P) := by ring

/-! ### Polynomial versus exponential -/

theorem poly_exp (A : ℝ) (k : ℕ) (a : ℝ) (ha : 0 < a) :
    ∃ N : ℕ, ∀ x : ℝ, (N : ℝ) ≤ x → A * x ^ k ≤ Real.exp (a * x) := by
  set C : ℝ := a ^ (k + 1) / (k + 1).factorial with hC
  have hC0 : 0 < C := by positivity
  refine ⟨⌈A / C⌉₊, fun x hx => ?_⟩
  have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg _) hx
  have hAx : A ≤ C * x := by
    have := le_trans (Nat.le_ceil (A / C)) hx
    rw [div_le_iff₀ hC0] at this
    linarith
  calc A * x ^ k ≤ (C * x) * x ^ k := mul_le_mul_of_nonneg_right hAx (by positivity)
    _ = (a * x) ^ (k + 1) / (k + 1).factorial := by rw [hC]; ring
    _ ≤ Real.exp (a * x) := Real.pow_div_factorial_le_exp _ (by positivity) _

theorem rpow_le_ceil (x c : ℝ) (hx : 1 ≤ x) : x ^ c ≤ x ^ (⌈c⌉₊ : ℕ) := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hx (Nat.le_ceil c)

theorem poly_bound (d : ℕ) (c δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 ≤ n →
      ((n : ℝ) + 1) ^ (2 * (d - 1)) * n * (n : ℝ) ^ c * (n : ℝ) ^ c * (n : ℝ) ^ c ≤
        Real.exp (δ / 4 * n) := by
  obtain ⟨N, hN⟩ := poly_exp ((2 : ℝ) ^ (2 * (d - 1))) (2 * (d - 1) + 1 + 3 * ⌈c⌉₊) (δ / 4)
    (by positivity)
  refine ⟨N, fun n hn hn1 => ?_⟩
  set x : ℝ := (n : ℝ) with hxdef
  have hx1 : 1 ≤ x := by rw [hxdef]; exact_mod_cast hn1
  have hx0 : 0 ≤ x := by linarith
  have h1 : (x + 1) ^ (2 * (d - 1)) ≤ (2 : ℝ) ^ (2 * (d - 1)) * x ^ (2 * (d - 1)) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have h2 := rpow_le_ceil x c hx1
  have hc0 : 0 ≤ x ^ c := Real.rpow_nonneg hx0 c
  have e : (2 : ℝ) ^ (2 * (d - 1)) * x ^ (2 * (d - 1) + 1 + 3 * ⌈c⌉₊) =
      (2 : ℝ) ^ (2 * (d - 1)) * x ^ (2 * (d - 1)) * x * x ^ (⌈c⌉₊ : ℕ) * x ^ (⌈c⌉₊ : ℕ) *
        x ^ (⌈c⌉₊ : ℕ) := by ring
  have hmain := hN x (by rw [hxdef]; exact_mod_cast hn)
  rw [e] at hmain
  refine le_trans ?_ hmain
  have hA : 0 ≤ (x + 1) ^ (2 * (d - 1)) * x := by positivity
  have h3 : (x + 1) ^ (2 * (d - 1)) * x ≤ (2 : ℝ) ^ (2 * (d - 1)) * x ^ (2 * (d - 1)) * x :=
    mul_le_mul_of_nonneg_right h1 hx0
  have h4 := mul_le_mul h3 h2 hc0 (by positivity)
  have h5 := mul_le_mul h4 h2 hc0 (by positivity)
  exact mul_le_mul h5 h2 hc0 (by positivity)

theorem final_ineq (x c δ F1 C2 : ℝ) (hx : 0 < x)
    (hpoly : C2 * x * x ^ c * x ^ c * x ^ c ≤ Real.exp (δ / 4 * x)) :
    C2 * (x * (x ^ c * Real.exp (x * (F1 - δ)))) ≤
      Real.exp (-(δ / 4 * x)) * ((x ^ (-c) * Real.exp (x * (F1 - δ / 4))) *
        (x ^ (-c) * Real.exp (x * (-(δ / 4))))) := by
  have hp : 0 < x ^ c := Real.rpow_pos_of_pos hx c
  have hE : 0 < Real.exp (x * (F1 - δ)) := Real.exp_pos _
  have e : Real.exp (-(δ / 4 * x)) * ((x ^ (-c) * Real.exp (x * (F1 - δ / 4))) *
        (x ^ (-c) * Real.exp (x * (-(δ / 4))))) =
      Real.exp (δ / 4 * x) * Real.exp (x * (F1 - δ)) / (x ^ c * x ^ c) := by
    rw [Real.rpow_neg hx.le]
    have h : Real.exp (-(δ / 4 * x)) * Real.exp (x * (F1 - δ / 4)) * Real.exp (x * (-(δ / 4))) =
        Real.exp (δ / 4 * x) * Real.exp (x * (F1 - δ)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      ring_nf
    calc _ = (Real.exp (-(δ / 4 * x)) * Real.exp (x * (F1 - δ / 4)) *
          Real.exp (x * (-(δ / 4)))) * (x ^ c * x ^ c)⁻¹ := by rw [mul_inv]; ring
      _ = _ := by rw [h, ← div_eq_mul_inv]
  rw [e, le_div_iff₀ (by positivity)]
  calc C2 * (x * (x ^ c * Real.exp (x * (F1 - δ)))) * (x ^ c * x ^ c) =
        (C2 * x * x ^ c * x ^ c * x ^ c) * Real.exp (x * (F1 - δ)) := by ring
    _ ≤ Real.exp (δ / 4 * x) * Real.exp (x * (F1 - δ)) :=
        mul_le_mul_of_nonneg_right hpoly hE.le

theorem cont_lower {d : ℕ} (β : ℝ) (m : Fin d → ℝ) (η : ℝ) (hη : 0 < η) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ x : Fin d → ℝ, ‖x - m‖ < τ → Fβ β m - η ≤ Fβ β x := by
  obtain ⟨τ, hτ, h⟩ := Metric.continuous_iff.mp (Fβ_continuous d β) m η hη
  refine ⟨τ, hτ, fun x hx => ?_⟩
  have := h x (by rwa [dist_eq_norm])
  rw [Real.dist_eq, abs_lt] at this
  linarith

theorem div_le_of_ceil (a b : ℝ) (hb : 0 < b) (n : ℕ) (h : ⌈a / b⌉₊ ≤ n) (hn : 0 < n) :
    a / n ≤ b := by
  have h1 := le_trans (Nat.le_ceil (a / b)) (show (⌈a / b⌉₊ : ℝ) ≤ n by exact_mod_cast h)
  rw [div_le_iff₀ hb] at h1
  rw [div_le_iff₀ (by exact_mod_cast hn)]
  linarith

/-! ### Assembly for a fixed `n` -/

theorem bnd {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (β c : ℝ) (m₁ : Fin d → ℝ) (ρ δ : ℝ)
    (hann : ∀ x ∈ orderedSimplex d, ρ / 2 ≤ ‖x - m₁‖ → ‖x - m₁‖ ≤ ρ → Fβ β x ≤ Fβ β m₁ - δ)
    (hρn : (d : ℝ) / n ≤ ρ / 2)
    (hC5 : ∀ lam : Omega d n,
      piβ β lam ≤ (n : ℝ) ^ c * Real.exp (n * (Fβ β (xOf lam) - F0 d β)))
    (lam μ : Omega d n) (hl : ‖xOf lam - m₁‖ < ρ) (hm : ¬ ‖xOf μ - m₁‖ < ρ)
    (hadj : Adj lam μ) :
    piβ β lam ≤ (n : ℝ) ^ c * Real.exp (n * ((Fβ β m₁ - F0 d β) - δ)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := adj_close hn lam μ hadj
  have h2 : (1 : ℝ) / n ≤ (d : ℝ) / n :=
    div_le_div_of_nonneg_right (by exact_mod_cast hd) hnR.le
  have h3 := norm_sub_le_norm_sub_add_norm_sub (xOf μ) (xOf lam) m₁
  rw [norm_sub_rev (xOf μ) (xOf lam)] at h3
  have hF := hann (xOf lam) (xOf_mem (by omega) lam) (by linarith) hl.le
  refine le_trans (hC5 lam) (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left (by linarith) hnR.le

theorem mass_lb {d n : ℕ} (β : ℝ) (S : Finset (Omega d n))
    (hpos : ∀ lam : Omega d n, 0 < piβ β lam)
    (lam : Omega d n) (hl : lam ∈ S) (A : ℝ) (hA : A ≤ piβ β lam) :
    A ≤ ∑ μ ∈ S, piβ β μ :=
  le_trans hA (Finset.single_le_sum (f := fun μ => piβ β μ) (fun j _ => (hpos j).le) hl)

theorem lower_pi {d n : ℕ} (hn : 1 ≤ n) (β c : ℝ) (m : Fin d → ℝ) (L η : ℝ)
    (hc : ∀ x, ‖x - m‖ ≤ (d : ℝ) / n → Fβ β m - η ≤ Fβ β x)
    (hC5 : ∀ lam : Omega d n,
      (n : ℝ) ^ (-c) * Real.exp (n * (Fβ β (xOf lam) - F0 d β)) ≤ piβ β lam)
    (hL : Fβ β m - F0 d β = L)
    (lam : Omega d n) (hlam : ‖xOf lam - m‖ ≤ (d : ℝ) / n) :
    (n : ℝ) ^ (-c) * Real.exp (n * (L - η)) ≤ piβ β lam := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hC5 lam)
  rw [Real.exp_le_exp]
  have := hc _ hlam
  exact mul_le_mul_of_nonneg_left (by linarith) hnR.le

theorem main_n (d : ℕ) (hd : 3 ≤ d) (β : ℝ) (hβ : 0 < β) (c : ℝ) (G : GellMann d) (n : ℕ)
    (hnd : d ≤ n) (m₁ m₂ : Fin d → ℝ) (hm₁ : m₁ ∈ orderedSimplex d)
    (hm₂ : m₂ ∈ orderedSimplex d) (ρ δ : ℝ) (hρ : 0 < ρ)
    (hF2 : Fβ β m₂ = F0 d β) (hsep : 2 * ρ ≤ ‖m₂ - m₁‖)
    (hann : ∀ x ∈ orderedSimplex d, ρ / 2 ≤ ‖x - m₁‖ → ‖x - m₁‖ ≤ ρ → Fβ β x ≤ Fβ β m₁ - δ)
    (hρn : (d : ℝ) / n ≤ ρ / 2)
    (hc1 : ∀ x, ‖x - m₁‖ ≤ (d : ℝ) / n → Fβ β m₁ - δ / 4 ≤ Fβ β x)
    (hc2 : ∀ x, ‖x - m₂‖ ≤ (d : ℝ) / n → Fβ β m₂ - δ / 4 ≤ Fβ β x)
    (hC5 : ∀ lam : Omega d n,
      (n : ℝ) ^ (-c) * Real.exp (n * (Fβ β (xOf lam) - F0 d β)) ≤ piβ β lam ∧
      piβ β lam ≤ (n : ℝ) ^ c * Real.exp (n * (Fβ β (xOf lam) - F0 d β)))
    (hpoly : ((n : ℝ) + 1) ^ (2 * (d - 1)) * n * (n : ℝ) ^ c * (n : ℝ) ^ c * (n : ℝ) ^ c ≤
      Real.exp (δ / 4 * n)) :
    ∃ S : Finset (Omega d n), S.Nonempty ∧ Sᶜ.Nonempty ∧
      (∑ lam ∈ S, ∑ μ ∈ Sᶜ, piβ β lam * (chain G β n lam μ).re) ≤
        Real.exp (-(δ / 4 * n)) * ((∑ lam ∈ S, piβ β lam) * (∑ lam ∈ Sᶜ, piβ β lam)) := by
  have hn1 : 1 ≤ n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  obtain ⟨-, -, -, -, hpos, -, -⟩ := corollary_3_4 d n (by omega) (by omega) G β hβ
  obtain ⟨l₁, hl₁⟩ := round_norm (n := n) (by omega) (by omega) hm₁
  obtain ⟨l₂, hl₂⟩ := round_norm (n := n) (by omega) (by omega) hm₂
  set S : Finset (Omega d n) := Finset.univ.filter fun lam => ‖xOf lam - m₁‖ < ρ with hS
  have hmem : ∀ lam, lam ∈ S ↔ ‖xOf lam - m₁‖ < ρ := fun lam => by simp [hS]
  have h1S : l₁ ∈ S := (hmem l₁).mpr (by linarith)
  have h2S : l₂ ∉ S := by
    rw [hmem, not_lt]
    have := norm_sub_le_norm_sub_add_norm_sub m₂ (xOf l₂) m₁
    rw [norm_sub_rev m₂ (xOf l₂)] at this
    linarith
  refine ⟨S, ⟨l₁, h1S⟩, ⟨l₂, Finset.mem_compl.mpr h2S⟩, ?_⟩
  have hflow := flow_le hd hnd G β hβ S _ (by positivity) fun lam hl μ hm hadj =>
    bnd (by omega) hn1 β c m₁ ρ δ hann hρn (fun l => (hC5 l).2) lam μ ((hmem lam).mp hl)
      (fun h => hm ((hmem μ).mpr h)) hadj
  have hA1 := mass_lb β S hpos l₁ h1S _ (lower_pi hn1 β c m₁ _ _ hc1 (fun l => (hC5 l).1) rfl l₁ hl₁)
  have hA2 := mass_lb β Sᶜ hpos l₂ (Finset.mem_compl.mpr h2S) _
    (lower_pi hn1 β c m₂ 0 _ hc2 (fun l => (hC5 l).1) (by rw [hF2, sub_self]) l₂ hl₂)
  refine le_trans hflow (le_trans (final_ineq (n : ℝ) c δ (Fβ β m₁ - F0 d β) _ hnR hpoly) ?_)
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [zero_sub] at hA2
  exact mul_le_mul hA1 hA2 (by positivity) (le_trans (by positivity) hA1)

end MBAux

open MFInterchange MBAux

theorem solution (d : ℕ) (hd : 3 ≤ d) (β : ℝ) (h₁ : βmin d < β)
    (h₂ : β < d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (G : GellMann d) (n : ℕ), N ≤ n →
      ∃ S : Finset (Omega d n), S.Nonempty ∧ Sᶜ.Nonempty ∧
        (∑ lam ∈ S, ∑ μ ∈ Sᶜ, piβ β lam * (chain G β n lam μ).re) ≤
          Real.exp (-(c * n)) * ((∑ lam ∈ S, piβ β lam) * (∑ lam ∈ Sᶜ, piβ β lam)) := by
  have hβ : 0 < β := lt_of_le_of_lt (βmin_nonneg d) h₁
  obtain ⟨m₁, hm₁, m₂, hm₂, ρ, δ, hρ, hδ, hF2, hsep, hann⟩ := continuum d hd β h₁ h₂
  obtain ⟨c, -, hC5⟩ := lemma_C_5 d (by omega) β hβ
  obtain ⟨τ₁, hτ₁, hc1⟩ := cont_lower β m₁ (δ / 4) (by positivity)
  obtain ⟨τ₂, hτ₂, hc2⟩ := cont_lower β m₂ (δ / 4) (by positivity)
  obtain ⟨Np, hNp⟩ := poly_bound d c δ hδ
  refine ⟨δ / 4, by positivity, max (max d Np) (max ⌈(d : ℝ) / (ρ / 2)⌉₊
    (max ⌈(d : ℝ) / (τ₁ / 2)⌉₊ ⌈(d : ℝ) / (τ₂ / 2)⌉₊)), fun G n hn => ?_⟩
  have hnd : d ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hρn := div_le_of_ceil d (ρ / 2) (by positivity) n (by omega) hn0
  have hτ1 := div_le_of_ceil d (τ₁ / 2) (by positivity) n (by omega) hn0
  have hτ2 := div_le_of_ceil d (τ₂ / 2) (by positivity) n (by omega) hn0
  exact main_n d hd β hβ c G n hnd m₁ m₂ hm₁ hm₂ ρ δ hρ hF2 hsep hann hρn
    (fun x hx => hc1 x (by linarith)) (fun x hx => hc2 x (by linarith))
    (fun lam => ⟨(hC5 n (by omega) lam).1, (hC5 n (by omega) lam).2.1⟩)
    (hNp n (by omega) (by omega))

-- Prove2me | solution 1 for PriceCapacities.UpperBound.proposition_5_7
-- status  : ACCEPTED   (prove)
-- author  : @sudarshan.shy
-- created : 2026-11-27T22:21:59.774681+00:00
-- url     : https://prove2.me/submissions/eb1852cd-f973-472b-b593-515d00f431cb

import Definitions.hex_68.hex_75.Def_PriceCapacities_UpperBound_Foundations
set_option autoImplicit true
set_option relaxedAutoImplicit false
namespace CapCoreset
open Finset
def HoeffdingRademacher : Prop :=
  ∀ (N : ℕ) (v : Fin N → ℝ) (t : ℝ), 0 ≤ t →
    ((Finset.univ.filter fun σ : Fin N → Bool => t ≤ |∑ s, sgn (σ s) * v s|).card : ℝ) /
      (Fintype.card (Fin N → Bool) : ℝ) ≤ 2 * Real.exp (-(t ^ 2) / (2 * ∑ s, v s ^ 2))

end CapCoreset

namespace CapCoreset

open Finset

namespace Hoeff

lemma card_signs (N : ℕ) : (Fintype.card (Fin N → Bool) : ℝ) = 2 ^ N := by
  simp

/-- The moment generating function of a Rademacher sum factorises. -/
lemma mgf_eq (N : ℕ) (v : Fin N → ℝ) (l : ℝ) :
    ∑ σ : Fin N → Bool, Real.exp (l * ∑ s, sgn (σ s) * v s) =
      ∏ s, (Real.exp (l * v s) + Real.exp (-(l * v s))) := by
  classical
  have h1 : ∀ s : Fin N, Real.exp (l * v s) + Real.exp (-(l * v s)) =
      ∑ b : Bool, Real.exp (l * (sgn b * v s)) := by
    intro s
    rw [Fintype.sum_bool]
    simp [sgn]
  rw [Finset.prod_congr rfl fun s _ => h1 s, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum, Real.exp_sum]

/-- `E exp(λ⟨σ,v⟩) ≤ exp(λ²‖v‖²/2)`, written as a sum over all `2^N` sign vectors. -/
lemma mgf_le (N : ℕ) (v : Fin N → ℝ) (l : ℝ) :
    ∑ σ : Fin N → Bool, Real.exp (l * ∑ s, sgn (σ s) * v s) ≤
      2 ^ N * Real.exp (l ^ 2 * (∑ s, v s ^ 2) / 2) := by
  rw [mgf_eq]
  have hf : ∀ s : Fin N, Real.exp (l * v s) + Real.exp (-(l * v s)) ≤
      2 * Real.exp ((l * v s) ^ 2 / 2) := by
    intro s
    have h := Real.cosh_le_exp_half_sq (l * v s)
    rw [Real.cosh_eq] at h
    linarith
  calc ∏ s, (Real.exp (l * v s) + Real.exp (-(l * v s)))
      ≤ ∏ s : Fin N, 2 * Real.exp ((l * v s) ^ 2 / 2) :=
        Finset.prod_le_prod (fun s _ => by positivity) fun s _ => hf s
    _ = 2 ^ N * Real.exp (l ^ 2 * (∑ s, v s ^ 2) / 2) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.exp_sum]
        congr 2
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun s _ => ?_
        ring

/-- One-sided Hoeffding bound, as a count of sign vectors. -/
lemma one_side (N : ℕ) (v : Fin N → ℝ) (t : ℝ) (ht : 0 ≤ t) (hV : 0 < ∑ s, v s ^ 2) :
    ((univ.filter fun σ : Fin N → Bool => t ≤ ∑ s, sgn (σ s) * v s).card : ℝ) ≤
      2 ^ N * Real.exp (-(t ^ 2) / (2 * ∑ s, v s ^ 2)) := by
  set V := ∑ s, v s ^ 2 with hVdef
  set l := t / V with hl
  have hl0 : 0 ≤ l := div_nonneg ht hV.le
  set A := univ.filter fun σ : Fin N → Bool => t ≤ ∑ s, sgn (σ s) * v s
  have hA : (A.card : ℝ) * Real.exp (l * t) ≤
      ∑ σ : Fin N → Bool, Real.exp (l * ∑ s, sgn (σ s) * v s) := by
    calc (A.card : ℝ) * Real.exp (l * t) = ∑ σ ∈ A, Real.exp (l * t) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ σ ∈ A, Real.exp (l * ∑ s, sgn (σ s) * v s) := by
          refine Finset.sum_le_sum fun σ hσ => ?_
          rw [Finset.mem_filter] at hσ
          exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hσ.2 hl0)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => (Real.exp_pos _).le
  have h2 := hA.trans (mgf_le N v l)
  have hexp : Real.exp (l ^ 2 * V / 2) = Real.exp (-(t ^ 2) / (2 * V)) * Real.exp (l * t) := by
    rw [← Real.exp_add]
    congr 1
    rw [hl]
    field_simp
    ring
  rw [hexp, ← mul_assoc] at h2
  exact le_of_mul_le_mul_right h2 (Real.exp_pos _)

end Hoeff

/-- **Hoeffding's inequality for Rademacher sums**, proved: the hypothesis
`HoeffdingRademacher` of `Cited.lean` holds. -/
theorem hoeffdingRademacher : HoeffdingRademacher := by
  classical
  intro N v t ht
  have hn : (0 : ℝ) < Fintype.card (Fin N → Bool) := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hn, Hoeff.card_signs]
  rcases (sum_nonneg fun s (_ : s ∈ univ) => sq_nonneg (v s)).eq_or_lt with hV | hV
  · -- `v = 0`: the right-hand side is `2`, and a fraction is at most `1`.
    rw [← hV, mul_zero, div_zero, Real.exp_zero]
    have h := Finset.card_le_univ (univ.filter fun σ : Fin N → Bool =>
      t ≤ |∑ s, sgn (σ s) * v s|)
    have h' : ((univ.filter fun σ : Fin N → Bool =>
        t ≤ |∑ s, sgn (σ s) * v s|).card : ℝ) ≤ 2 ^ N := by
      rw [← Hoeff.card_signs]; exact_mod_cast h
    have : (0 : ℝ) ≤ 2 ^ N := by positivity
    linarith
  · have hsub : (univ.filter fun σ : Fin N → Bool => t ≤ |∑ s, sgn (σ s) * v s|) ⊆
        (univ.filter fun σ : Fin N → Bool => t ≤ ∑ s, sgn (σ s) * v s) ∪
          (univ.filter fun σ : Fin N → Bool => t ≤ ∑ s, sgn (σ s) * (-v) s) := by
      intro σ hσ
      simp only [mem_filter, mem_univ, true_and, mem_union] at hσ ⊢
      rcases le_abs.1 hσ with h | h
      · exact Or.inl h
      · right
        simpa [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] using h
    have hV' : ∑ s, (-v) s ^ 2 = ∑ s, v s ^ 2 := by simp
    have h1 := Hoeff.one_side N v t ht hV
    have h2 := Hoeff.one_side N (-v) t ht (by rw [hV']; exact hV)
    rw [hV'] at h2
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    have hc' : ((univ.filter fun σ : Fin N → Bool => t ≤ |∑ s, sgn (σ s) * v s|).card : ℝ) ≤
        ((univ.filter fun σ : Fin N → Bool => t ≤ ∑ s, sgn (σ s) * v s).card : ℝ) +
          ((univ.filter fun σ : Fin N → Bool => t ≤ ∑ s, sgn (σ s) * (-v) s).card : ℝ) := by
      exact_mod_cast hc
    linarith

end CapCoreset

namespace CapCoreset
open Finset
namespace A1

lemma layer_bound (a y : ℝ) (L : ℕ) :
    min y (a * 2 ^ L) ≤ a + ∑ i ∈ range L, if a * 2 ^ i ≤ y then a * 2 ^ i else 0 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ]
    split_ifs with h
    · have h1 : min y (a * 2 ^ (L + 1)) ≤ a * 2 ^ (L + 1) := min_le_right _ _
      have h2 : min y (a * 2 ^ L) = a * 2 ^ L := min_eq_right h
      rw [pow_succ] at h1 ⊢
      have h3 : a * (2 ^ L * 2) = 2 * (a * 2 ^ L) := by ring
      linarith
    · push_neg at h
      have h1 : min y (a * 2 ^ (L + 1)) ≤ y := min_le_left _ _
      have h2 : min y (a * 2 ^ L) = y := min_eq_left h.le
      linarith

lemma geom_half (L : ℕ) : ∑ i ∈ range L, (1 / 2 : ℝ) ^ i = 2 - 2 * (1 / 2) ^ L := by
  induction L with
  | zero => norm_num
  | succ L ih => rw [sum_range_succ, ih, pow_succ]; ring

lemma pow_tower (M : ℝ) (hM : 2 ≤ M) (i : ℕ) : M * 4 ^ i ≤ M ^ (2 ^ (i + 1)) := by
  have h1 : 2 * i + 1 ≤ 2 ^ (i + 1) := by
    have := i.lt_two_pow_self
    rw [pow_succ]; omega
  calc M * 4 ^ i = M * 2 ^ (2 * i) := by rw [pow_mul]; norm_num
    _ ≤ M * M ^ (2 * i) := by gcongr
    _ = M ^ (2 * i + 1) := by ring
    _ ≤ M ^ (2 ^ (i + 1)) := pow_le_pow_right₀ (by linarith) h1

lemma tail_count (hH : HoeffdingRademacher) (N K : ℕ) (u : Fin (K + 1) → Fin N → ℝ) (R : ℝ)
    (hR : 0 < R) (hu : ∀ i, ∑ s, u i s ^ 2 ≤ R ^ 2) (w : ℝ) (hw : 0 < w) :
    ((univ.filter fun σ : Fin N → Bool =>
        w ≤ univ.sup' univ_nonempty fun i => (∑ s, sgn (σ s) * u i s) ^ 2).card : ℝ)
      ≤ (K + 1) * ((Fintype.card (Fin N → Bool) : ℝ) * (2 * Real.exp (-w / (2 * R ^ 2)))) := by
  have hsub : (univ.filter fun σ : Fin N → Bool =>
        w ≤ univ.sup' univ_nonempty fun i => (∑ s, sgn (σ s) * u i s) ^ 2)
      ⊆ univ.biUnion fun i => univ.filter fun σ : Fin N → Bool =>
          Real.sqrt w ≤ |∑ s, sgn (σ s) * u i s| := by
    intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ
    obtain ⟨i, -, hi⟩ := (Finset.le_sup'_iff _).1 hσ
    simp only [mem_biUnion, mem_univ, mem_filter, true_and]
    exact ⟨i, by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hi⟩
  have hcard := (card_le_card hsub).trans card_biUnion_le
  have hn : (0 : ℝ) < Fintype.card (Fin N → Bool) := by exact_mod_cast Fintype.card_pos
  have hi : ∀ i, ((univ.filter fun σ : Fin N → Bool =>
        Real.sqrt w ≤ |∑ s, sgn (σ s) * u i s|).card : ℝ)
      ≤ (Fintype.card (Fin N → Bool) : ℝ) * (2 * Real.exp (-w / (2 * R ^ 2))) := by
    intro i
    by_cases hs : ∑ s, u i s ^ 2 = 0
    · have h0 : ∀ s, u i s = 0 := by
        intro s
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => sq_nonneg (u i s))).1 hs s
          (mem_univ _)
        exact pow_eq_zero_iff two_ne_zero |>.1 this
      have : (univ.filter fun σ : Fin N → Bool =>
          Real.sqrt w ≤ |∑ s, sgn (σ s) * u i s|) = ∅ := by
        apply filter_eq_empty_iff.2
        intro σ _
        simp [h0, Real.sqrt_pos.2 hw]
      rw [this]; simp only [card_empty, Nat.cast_zero]; positivity
    · have hs' : 0 < ∑ s, u i s ^ 2 :=
        lt_of_le_of_ne (sum_nonneg fun s _ => sq_nonneg _) (Ne.symm hs)
      have h1 := hH N (u i) (Real.sqrt w) (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt hw.le, div_le_iff₀ hn] at h1
      have h2 : Real.exp (-w / (2 * ∑ s, u i s ^ 2)) ≤ Real.exp (-w / (2 * R ^ 2)) := by
        apply Real.exp_le_exp.2
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left hw.le (by positivity) (by linarith [hu i])
      nlinarith
  calc _ ≤ ((∑ i : Fin (K + 1), (univ.filter fun σ : Fin N → Bool =>
          Real.sqrt w ≤ |∑ s, sgn (σ s) * u i s|).card : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = ∑ i : Fin (K + 1), ((univ.filter fun σ : Fin N → Bool =>
          Real.sqrt w ≤ |∑ s, sgn (σ s) * u i s|).card : ℝ) := by push_cast; rfl
    _ ≤ ∑ i : Fin (K + 1), (Fintype.card (Fin N → Bool) : ℝ) *
          (2 * Real.exp (-w / (2 * R ^ 2))) := sum_le_sum fun i _ => hi i
    _ = _ := by simp

end A1

/-- **Proposition A.1** (a bound for finitely many vectors), from Hoeffding:
`(E_σ max_{i ≤ K} |⟨σ, u_i⟩|²)^{1/2} ≲ R (log 2K)^{1/2}`. -/
theorem prop_A_1 (hH : HoeffdingRademacher) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N K : ℕ) (u : Fin (K + 1) → Fin N → ℝ) (R : ℝ), 0 ≤ R →
      (∀ i, ∑ s, u i s ^ 2 ≤ R ^ 2) →
      (∑ σ : Fin N → Bool, (Finset.univ.sup' Finset.univ_nonempty
          fun i => (∑ s, sgn (σ s) * u i s) ^ 2)) / (Fintype.card (Fin N → Bool) : ℝ)
        ≤ C * R ^ 2 * Real.log (2 * (K + 1)) := by
  refine ⟨12, by norm_num, ?_⟩
  intro N K u R hR hu
  have hn : (0 : ℝ) < Fintype.card (Fin N → Bool) := by exact_mod_cast Fintype.card_pos
  have hM : (2 : ℝ) ≤ 2 * (K + 1) := by
    have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    linarith
  have hlogM : 0 < Real.log (2 * (K + 1)) := Real.log_pos (by linarith)
  have hY0 : ∀ σ : Fin N → Bool, 0 ≤ univ.sup' univ_nonempty
      fun i => (∑ s, sgn (σ s) * u i s) ^ 2 := fun σ =>
    (sq_nonneg _).trans (le_sup' (fun i => (∑ s, sgn (σ s) * u i s) ^ 2) (mem_univ 0))
  rcases hR.eq_or_lt with h0 | hRpos
  · subst h0
    have hu0 : ∀ i s, u i s = 0 := by
      intro i s
      have h := hu i
      have hs : ∑ s, u i s ^ 2 = 0 :=
        le_antisymm (by simpa using h) (sum_nonneg fun s _ => sq_nonneg _)
      exact pow_eq_zero_iff two_ne_zero |>.1
        ((Finset.sum_eq_zero_iff_of_nonneg (fun s _ => sq_nonneg (u i s))).1 hs s (mem_univ _))
    simp [hu0]
  set M : ℝ := 2 * (K + 1) with hMdef
  set a : ℝ := 4 * R ^ 2 * Real.log M with hadef
  have ha : 0 < a := by positivity
  set n : ℝ := (Fintype.card (Fin N → Bool) : ℝ) with hndef
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt ((∑ σ : Fin N → Bool, univ.sup' univ_nonempty
      fun i => (∑ s, sgn (σ s) * u i s) ^ 2) / a) (by norm_num : (1 : ℝ) < 2)
  have hpt : ∀ σ : Fin N → Bool, univ.sup' univ_nonempty
      (fun i => (∑ s, sgn (σ s) * u i s) ^ 2) ≤ a + ∑ i ∈ range L,
        if a * 2 ^ i ≤ univ.sup' univ_nonempty (fun i => (∑ s, sgn (σ s) * u i s) ^ 2)
        then a * 2 ^ i else 0 := by
    intro σ
    have hle : univ.sup' univ_nonempty (fun i => (∑ s, sgn (σ s) * u i s) ^ 2) ≤ a * 2 ^ L := by
      have h1 := single_le_sum (f := fun σ : Fin N → Bool => univ.sup' univ_nonempty
        (fun i => (∑ s, sgn (σ s) * u i s) ^ 2)) (fun σ _ => hY0 σ) (mem_univ σ)
      have h2 := (div_lt_iff₀ ha).1 hL
      linarith
    have := A1.layer_bound a (univ.sup' univ_nonempty
      (fun i => (∑ s, sgn (σ s) * u i s) ^ 2)) L
    rwa [min_eq_left hle] at this
  have hexp : ∀ i : ℕ, Real.exp (-(a * 2 ^ i) / (2 * R ^ 2)) = (M ^ (2 ^ (i + 1)))⁻¹ := by
    intro i
    have : -(a * 2 ^ i) / (2 * R ^ 2) = -(((2 ^ (i + 1) : ℕ) : ℝ) * Real.log M) := by
      rw [hadef]; push_cast; field_simp; ring
    rw [this, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by linarith)]
  have hterm : ∀ i : ℕ, a * 2 ^ i * ((univ.filter fun σ : Fin N → Bool =>
        a * 2 ^ i ≤ univ.sup' univ_nonempty fun i => (∑ s, sgn (σ s) * u i s) ^ 2).card : ℝ)
      ≤ a * n * (1 / 2) ^ i := by
    intro i
    have h1 := A1.tail_count hH N K u R hRpos hu (a * 2 ^ i) (by positivity)
    rw [neg_div, ← neg_div, hexp i] at h1
    have hP : 0 < M ^ (2 ^ (i + 1)) := by positivity
    have hT := A1.pow_tower M hM i
    have h4 : (1 / 2 : ℝ) ^ i * 4 ^ i = 2 ^ i := by rw [← mul_pow]; norm_num
    have h5 : M * 2 ^ i * (M ^ (2 ^ (i + 1)))⁻¹ ≤ (1 / 2) ^ i := by
      rw [← div_eq_mul_inv, div_le_iff₀ hP]
      have h12 : (0 : ℝ) ≤ (1 / 2) ^ i := by positivity
      calc M * 2 ^ i = (1 / 2) ^ i * (M * 4 ^ i) := by rw [← h4]; ring
        _ ≤ (1 / 2) ^ i * M ^ (2 ^ (i + 1)) := mul_le_mul_of_nonneg_left hT h12
    have ha2 : 0 ≤ a * 2 ^ i := by positivity
    calc a * 2 ^ i * _ ≤ a * 2 ^ i * ((K + 1) * (n * (2 * (M ^ (2 ^ (i + 1)))⁻¹))) :=
          mul_le_mul_of_nonneg_left h1 ha2
      _ = a * n * (M * 2 ^ i * (M ^ (2 ^ (i + 1)))⁻¹) := by rw [hMdef]; ring
      _ ≤ a * n * (1 / 2) ^ i := mul_le_mul_of_nonneg_left h5 (by positivity)
  have hsum : ∑ σ : Fin N → Bool, univ.sup' univ_nonempty
      (fun i => (∑ s, sgn (σ s) * u i s) ^ 2) ≤ 3 * (n * a) := by
    calc _ ≤ ∑ σ : Fin N → Bool, (a + ∑ i ∈ range L,
        if a * 2 ^ i ≤ univ.sup' univ_nonempty (fun i => (∑ s, sgn (σ s) * u i s) ^ 2)
        then a * 2 ^ i else 0) := sum_le_sum fun σ _ => hpt σ
      _ = n * a + ∑ i ∈ range L, a * 2 ^ i * ((univ.filter fun σ : Fin N → Bool =>
          a * 2 ^ i ≤ univ.sup' univ_nonempty fun i => (∑ s, sgn (σ s) * u i s) ^ 2).card :
            ℝ) := by
        rw [sum_add_distrib, sum_comm]
        simp only [sum_const, card_univ, nsmul_eq_mul, Finset.sum_ite]
        congr 1
        refine sum_congr rfl fun i _ => ?_
        ring
      _ ≤ n * a + ∑ i ∈ range L, a * n * (1 / 2) ^ i := by
        have := sum_le_sum fun i (_ : i ∈ range L) => hterm i
        linarith
      _ ≤ 3 * (n * a) := by
        rw [← mul_sum, A1.geom_half]
        have : (0 : ℝ) ≤ (1 / 2) ^ L := by positivity
        nlinarith [mul_pos ha hn]
  rw [div_le_iff₀ hn]
  calc _ ≤ 3 * (n * a) := hsum
    _ = 12 * R ^ 2 * Real.log M * n := by rw [hadef]; ring

end CapCoreset

namespace CapCoreset

open Finset

namespace Dud

/-! ### Euclidean norm on `Fin N → ℝ` -/

/-- The Euclidean norm `√(∑ w_s²)` of a plain vector. -/
noncomputable def l2 {N : ℕ} (w : Fin N → ℝ) : ℝ := Real.sqrt (∑ s, w s ^ 2)

lemma l2_nonneg {N : ℕ} (w : Fin N → ℝ) : 0 ≤ l2 w := Real.sqrt_nonneg _

lemma l2_eq_norm {N : ℕ} (w : Fin N → ℝ) :
    l2 w = ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin N))‖ := by
  rw [EuclideanSpace.norm_eq, l2]
  simp

lemma l2_add_le {N : ℕ} (a b : Fin N → ℝ) : l2 (a + b) ≤ l2 a + l2 b := by
  rw [l2_eq_norm, l2_eq_norm, l2_eq_norm, WithLp.toLp_add]
  exact norm_add_le _ _

lemma l2_sub_comm {N : ℕ} (a b : Fin N → ℝ) : l2 (a - b) = l2 (b - a) := by
  unfold l2
  congr 1
  refine sum_congr rfl fun s _ => ?_
  simp only [Pi.sub_apply]
  ring

lemma l2_le_of_sq {N : ℕ} {w : Fin N → ℝ} {r : ℝ} (hr : 0 ≤ r) (h : ∑ s, w s ^ 2 ≤ r ^ 2) :
    l2 w ≤ r := by
  unfold l2
  calc Real.sqrt (∑ s, w s ^ 2) ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt h
    _ = r := Real.sqrt_sq hr

lemma sq_le_of_l2 {N : ℕ} {w : Fin N → ℝ} {r : ℝ} (h : l2 w ≤ r) : ∑ s, w s ^ 2 ≤ r ^ 2 := by
  have h0 : 0 ≤ ∑ s, w s ^ 2 := sum_nonneg fun s _ => sq_nonneg _
  have := pow_le_pow_left₀ (l2_nonneg w) h 2
  rwa [l2, Real.sq_sqrt h0] at this

/-! ### Rademacher sums -/

/-- The Rademacher sum `⟨σ, w⟩`. -/
noncomputable def X {N : ℕ} (σ : Fin N → Bool) (w : Fin N → ℝ) : ℝ := ∑ s, sgn (σ s) * w s

lemma X_add {N : ℕ} (σ : Fin N → Bool) (a b : Fin N → ℝ) : X σ (a + b) = X σ a + X σ b := by
  simp [X, mul_add, sum_add_distrib]

lemma X_sum {N : ℕ} (σ : Fin N → Bool) (s : Finset ℕ) (f : ℕ → Fin N → ℝ) :
    X σ (∑ j ∈ s, f j) = ∑ j ∈ s, X σ (f j) := by
  unfold X
  simp only [Finset.sum_apply, mul_sum]
  exact sum_comm

lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> norm_num [sgn]

/-- Cauchy–Schwarz: `|⟨σ, w⟩| ≤ √N · ‖w‖`. -/
lemma abs_X_le {N : ℕ} (σ : Fin N → Bool) (w : Fin N → ℝ) :
    |X σ w| ≤ Real.sqrt N * l2 w := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun s => sgn (σ s)) w
  simp only [sgn_sq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  rw [← Real.sqrt_sq_eq_abs, l2, ← Real.sqrt_mul (Nat.cast_nonneg N)]
  exact Real.sqrt_le_sqrt h

/-- Proposition A.1 for a nonempty finite set of vectors:
`E_σ max_{u ∈ U} ⟨σ,u⟩² ≤ C r² log(2|U|)`. -/
lemma max_finset (CA : ℝ) (hA : ∀ (N K : ℕ) (u : Fin (K + 1) → Fin N → ℝ) (R : ℝ), 0 ≤ R →
      (∀ i, ∑ s, u i s ^ 2 ≤ R ^ 2) →
      (∑ σ : Fin N → Bool, (Finset.univ.sup' Finset.univ_nonempty
          fun i => (∑ s, sgn (σ s) * u i s) ^ 2)) / (Fintype.card (Fin N → Bool) : ℝ)
        ≤ CA * R ^ 2 * Real.log (2 * (K + 1)))
    {N : ℕ} (U : Finset (Fin N → ℝ)) (hU : U.Nonempty) (r : ℝ) (hr : 0 ≤ r)
    (hUr : ∀ u ∈ U, ∑ s, u s ^ 2 ≤ r ^ 2) :
    (∑ σ : Fin N → Bool, U.sup' hU fun u => X σ u ^ 2) / (Fintype.card (Fin N → Bool) : ℝ)
      ≤ CA * r ^ 2 * Real.log (2 * U.card) := by
  obtain ⟨K, hK⟩ : ∃ K, U.card = K + 1 := ⟨U.card - 1, by have := hU.card_pos; omega⟩
  let e : U ≃ Fin (K + 1) := U.equivFin.trans (finCongr hK)
  let u : Fin (K + 1) → Fin N → ℝ := fun i => (e.symm i).1
  have hu : ∀ i, ∑ s, u i s ^ 2 ≤ r ^ 2 := fun i => hUr _ (e.symm i).2
  have hsup : ∀ σ : Fin N → Bool, (U.sup' hU fun u => X σ u ^ 2) =
      Finset.univ.sup' Finset.univ_nonempty fun i => (∑ s, sgn (σ s) * u i s) ^ 2 := by
    intro σ
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun x hx => ?_
      have hx' : u (e ⟨x, hx⟩) = x := by simp [u]
      calc X σ x ^ 2 = (∑ s, sgn (σ s) * u (e ⟨x, hx⟩) s) ^ 2 := by rw [hx']; rfl
        _ ≤ _ := Finset.le_sup' (fun i => (∑ s, sgn (σ s) * u i s) ^ 2) (mem_univ _)
    · exact Finset.sup'_le _ _ fun i _ =>
        Finset.le_sup' (fun u => X σ u ^ 2) (e.symm i).2
  have h := hA N K u r hr hu
  simp only [hsup]
  rw [hK]; push_cast
  exact h

/-! ### The chaining construction -/

section Chain

variable {N : ℕ} {V : Set (Fin N → ℝ)} {R : ℝ}
  (nets : ℕ → Finset (Fin N → ℝ)) (hnets : ∀ j, IsNet V (R / 2 ^ j) (nets j))

/-- A net point `π_j v ∈ nets j` within `R 2^{-j}` of `v`. -/
noncomputable def proj (j : ℕ) (v : Fin N → ℝ) : Fin N → ℝ := by
  classical
  exact if hv : v ∈ V then Classical.choose (hnets j v hv) else 0

include hnets in
lemma proj_spec (j : ℕ) {v : Fin N → ℝ} (hv : v ∈ V) :
    proj nets hnets j v ∈ nets j ∧ ∑ s, (v s - proj nets hnets j v s) ^ 2 ≤ (R / 2 ^ j) ^ 2 := by
  classical
  unfold proj
  rw [dif_pos hv]
  exact Classical.choose_spec (hnets j v hv)

include hnets in
lemma l2_proj (hR : 0 < R) (j : ℕ) {v : Fin N → ℝ} (hv : v ∈ V) :
    l2 (v - proj nets hnets j v) ≤ R / 2 ^ j :=
  l2_le_of_sq (by positivity) (by simpa [Pi.sub_apply] using (proj_spec nets hnets j hv).2)

/-- The `j`-th link of the chain. -/
noncomputable def link (j : ℕ) (v : Fin N → ℝ) : Fin N → ℝ :=
  if j = 0 then proj nets hnets 0 v else proj nets hnets j v - proj nets hnets (j - 1) v

lemma sum_link (L : ℕ) (v : Fin N → ℝ) :
    ∑ j ∈ range (L + 1), link nets hnets j v = proj nets hnets L v := by
  induction L with
  | zero => simp [link]
  | succ L ih =>
    rw [sum_range_succ, ih]
    simp [link]

/-- The finite set of possible `j`-th links. -/
noncomputable def links (R : ℝ) (j : ℕ) : Finset (Fin N → ℝ) := by
  classical
  exact if j = 0 then (nets 0).filter fun u => ∑ s, u s ^ 2 ≤ (3 * R / 2 ^ j) ^ 2
    else ((nets j ×ˢ nets (j - 1)).image fun p => p.1 - p.2).filter
      fun u => ∑ s, u s ^ 2 ≤ (3 * R / 2 ^ j) ^ 2

lemma links_bound (j : ℕ) : ∀ u ∈ links nets R j, ∑ s, u s ^ 2 ≤ (3 * R / 2 ^ j) ^ 2 := by
  classical
  intro u hu
  unfold links at hu
  split_ifs at hu <;> exact (mem_filter.1 hu).2

lemma links_card (j : ℕ) :
    (links nets R j).card ≤ if j = 0 then (nets 0).card else (nets j).card * (nets (j - 1)).card := by
  classical
  unfold links
  split_ifs
  · exact card_filter_le _ _
  · exact (card_filter_le _ _).trans (card_image_le.trans (card_product _ _).le)

include hnets in
lemma link_mem (hR : 0 < R) (j : ℕ) {v : Fin N → ℝ} (hv : v ∈ V)
    (hvR : ∑ s, v s ^ 2 ≤ R ^ 2) : link nets hnets j v ∈ links nets R j := by
  classical
  unfold link links
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [if_true, mem_filter]
    refine ⟨(proj_spec nets hnets 0 hv).1, sq_le_of_l2 ?_⟩
    have h1 := l2_add_le v (proj nets hnets 0 v - v)
    have h2 : v + (proj nets hnets 0 v - v) = proj nets hnets 0 v := by abel
    rw [h2, l2_sub_comm] at h1
    have h3 := l2_proj nets hnets hR 0 hv
    have h4 : l2 v ≤ R := l2_le_of_sq hR.le hvR
    simp only [pow_zero, div_one] at h3 ⊢
    linarith
  · have hj0 : j ≠ 0 := hj.ne'
    simp only [hj0, if_false, mem_filter, mem_image, mem_product]
    refine ⟨⟨(proj nets hnets j v, proj nets hnets (j - 1) v),
      ⟨(proj_spec nets hnets j hv).1, (proj_spec nets hnets (j - 1) hv).1⟩, rfl⟩,
      sq_le_of_l2 ?_⟩
    have h1 := l2_add_le (proj nets hnets j v - v) (v - proj nets hnets (j - 1) v)
    have h2 : proj nets hnets j v - v + (v - proj nets hnets (j - 1) v) =
        proj nets hnets j v - proj nets hnets (j - 1) v := by abel
    rw [h2, l2_sub_comm (proj nets hnets j v) v] at h1
    have h3 := l2_proj nets hnets hR j hv
    have h4 := l2_proj nets hnets hR (j - 1) hv
    have h5 : (2 : ℝ) ^ j = 2 * 2 ^ (j - 1) := by
      rw [← pow_succ']; congr 1; omega
    have h6 : R / 2 ^ (j - 1) = 2 * (R / 2 ^ j) := by
      rw [h5]; field_simp
    have h7 : 3 * R / 2 ^ j = 3 * (R / 2 ^ j) := by ring
    rw [h7]
    linarith

end Chain

end Dud

open Dud in
/-- **Dudley's inequality** (dyadic chaining form), proved: the hypothesis
`DudleyInequality` of `Cited.lean` holds. -/
theorem dudleyInequality : DudleyInequality := by
  classical
  obtain ⟨CA, hCA, hA⟩ := prop_A_1 hoeffdingRademacher
  refine ⟨72 * CA + 2, by positivity, ?_⟩
  intro N V R hR hV nets hnets L
  have hn : (0 : ℝ) < Fintype.card (Fin N → Bool) := by exact_mod_cast Fintype.card_pos
  set n : ℝ := (Fintype.card (Fin N → Bool) : ℝ) with hndef
  -- the right-hand side is nonnegative
  set S : ℝ := ∑ j ∈ range (L + 1), R / 2 ^ j * Real.sqrt (Real.log (2 * (nets j).card))
    with hSdef
  have hRHS : 0 ≤ (72 * CA + 2) * (N * (R / 2 ^ L) ^ 2 + S ^ 2) := by positivity
  rcases V.eq_empty_or_nonempty with hVe | ⟨v₀, hv₀⟩
  · -- empty `V`: every supremum is `sSup ∅ = 0`
    unfold radSupSq
    simp [hVe]
    exact hRHS
  -- every net is nonempty
  have hnet_ne : ∀ j, (nets j).Nonempty := fun j =>
    ⟨_, (proj_spec nets hnets j hv₀).1⟩
  have hcard1 : ∀ j, (1 : ℝ) ≤ (nets j).card := fun j => by
    exact_mod_cast (hnet_ne j).card_pos
  have hlog : ∀ j, 0 < Real.log (2 * (nets j).card) := fun j =>
    Real.log_pos (by linarith [hcard1 j])
  -- the chaining weights
  set b : ℕ → ℝ := fun j => R / 2 ^ j * Real.sqrt (Real.log (2 * (nets j).card)) with hbdef
  have hb : ∀ j, 0 < b j := fun j => by
    simp only [hbdef]; exact mul_pos (by positivity) (Real.sqrt_pos.2 (hlog j))
  have hb2 : ∀ j, b j ^ 2 = (R / 2 ^ j) ^ 2 * Real.log (2 * (nets j).card) := fun j => by
    simp only [hbdef]; rw [mul_pow, Real.sq_sqrt (hlog j).le]
  set w : ℕ → ℝ := fun j => b j + if j = 0 then 0 else b (j - 1) with hwdef
  have hw : ∀ j, 0 < w j := fun j => by
    simp only [hwdef]; split_ifs
    · simpa using hb j
    · exact add_pos (hb j) (hb _)
  have hwsum : ∑ j ∈ range (L + 1), w j ≤ 2 * S := by
    have h1 : ∑ j ∈ range (L + 1), (if j = 0 then 0 else b (j - 1)) =
        ∑ i ∈ range L, b i := by
      rw [sum_range_succ']
      simp
    have h2 : ∑ i ∈ range L, b i ≤ S := by
      rw [hSdef, sum_range_succ]
      linarith [hb L]
    simp only [hwdef, sum_add_distrib, h1]
    linarith
  -- the sets of links and their maxima
  have hlinks_ne : ∀ j, (links nets R j).Nonempty := fun j =>
    ⟨_, link_mem nets hnets hR j hv₀ (hV v₀ hv₀)⟩
  set Y : ℕ → (Fin N → Bool) → ℝ := fun j σ =>
    (links nets R j).sup' (hlinks_ne j) fun u => X σ u ^ 2 with hYdef
  have hY0 : ∀ j σ, 0 ≤ Y j σ := fun j σ => by
    obtain ⟨u, hu⟩ := hlinks_ne j
    exact (sq_nonneg _).trans (Finset.le_sup' (fun u => X σ u ^ 2) hu)
  -- Proposition A.1 for each set of links
  have hEY : ∀ j, (∑ σ : Fin N → Bool, Y j σ) / n ≤ 9 * CA * w j ^ 2 := by
    intro j
    have h1 := max_finset CA hA (links nets R j) (hlinks_ne j) (3 * R / 2 ^ j)
      (by positivity) (links_bound nets j)
    refine h1.trans ?_
    have hc := links_card nets (R := R) j
    have hlc : (1 : ℝ) ≤ (links nets R j).card := by exact_mod_cast (hlinks_ne j).card_pos
    have h3R : (3 * R / 2 ^ j) ^ 2 = 9 * (R / 2 ^ j) ^ 2 := by ring
    rw [h3R]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp only [if_true] at hc
      have hc' : ((links nets R 0).card : ℝ) ≤ (nets 0).card := by exact_mod_cast hc
      have hlg : Real.log (2 * (links nets R 0).card) ≤ Real.log (2 * (nets 0).card) :=
        Real.log_le_log (by linarith) (by linarith)
      have hw0 : w 0 = b 0 := by simp [hwdef]
      rw [hw0, hb2 0]
      have : 0 ≤ CA * (9 * (R / 2 ^ 0) ^ 2) := by positivity
      nlinarith
    · have hj0 : j ≠ 0 := hj.ne'
      simp only [hj0, if_false] at hc
      have hc' : ((links nets R j).card : ℝ) ≤ (nets j).card * (nets (j - 1)).card := by
        exact_mod_cast hc
      have hlg : Real.log (2 * (links nets R j).card) ≤
          Real.log (2 * (nets j).card) + Real.log (2 * (nets (j - 1)).card) := by
        rw [← Real.log_mul (by linarith [hcard1 j]) (by linarith [hcard1 (j - 1)])]
        apply Real.log_le_log (by linarith)
        nlinarith [hcard1 j, hcard1 (j - 1)]
      have h5 : (2 : ℝ) ^ j = 2 * 2 ^ (j - 1) := by
        rw [← pow_succ']; congr 1; omega
      have h6 : (R / 2 ^ j) ^ 2 * Real.log (2 * (nets (j - 1)).card) = b (j - 1) ^ 2 / 4 := by
        rw [hb2, h5]; field_simp; ring
      have hwj : w j = b j + b (j - 1) := by simp [hwdef, hj0]
      have hR2 : 0 ≤ (R / 2 ^ j) ^ 2 := by positivity
      have key : (R / 2 ^ j) ^ 2 * Real.log (2 * (links nets R j).card) ≤
          b j ^ 2 + b (j - 1) ^ 2 := by
        calc (R / 2 ^ j) ^ 2 * Real.log (2 * (links nets R j).card)
            ≤ (R / 2 ^ j) ^ 2 * (Real.log (2 * (nets j).card) +
              Real.log (2 * (nets (j - 1)).card)) := mul_le_mul_of_nonneg_left hlg hR2
          _ = b j ^ 2 + b (j - 1) ^ 2 / 4 := by rw [mul_add, h6, hb2 j]
          _ ≤ b j ^ 2 + b (j - 1) ^ 2 := by nlinarith [sq_nonneg (b (j - 1))]
      have hsq : b j ^ 2 + b (j - 1) ^ 2 ≤ w j ^ 2 := by
        rw [hwj]; nlinarith [hb j, hb (j - 1)]
      calc CA * (9 * (R / 2 ^ j) ^ 2) * Real.log (2 * (links nets R j).card)
          = 9 * CA * ((R / 2 ^ j) ^ 2 * Real.log (2 * (links nets R j).card)) := by ring
        _ ≤ 9 * CA * w j ^ 2 := by
          apply mul_le_mul_of_nonneg_left (key.trans hsq) (by positivity)
  -- the pointwise chaining bound
  set T : ℝ := Real.sqrt N * (R / 2 ^ L) with hTdef
  have hT : 0 ≤ T := by positivity
  have hpt : ∀ σ : Fin N → Bool, ∀ v ∈ V,
      |X σ v| ≤ ∑ j ∈ range (L + 1), Real.sqrt (Y j σ) + T := by
    intro σ v hv
    have hdec : v = ∑ j ∈ range (L + 1), link nets hnets j v + (v - proj nets hnets L v) := by
      rw [sum_link]; abel
    have hlink : ∀ j, |X σ (link nets hnets j v)| ≤ Real.sqrt (Y j σ) := by
      intro j
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (Finset.le_sup' (fun u => X σ u ^ 2)
        (link_mem nets hnets hR j hv (hV v hv)))
    have htail : |X σ (v - proj nets hnets L v)| ≤ T :=
      (abs_X_le σ _).trans (mul_le_mul_of_nonneg_left (l2_proj nets hnets hR L hv)
        (Real.sqrt_nonneg _))
    calc |X σ v| = |∑ j ∈ range (L + 1), X σ (link nets hnets j v) +
          X σ (v - proj nets hnets L v)| := by
          conv_lhs => rw [hdec]
          rw [X_add, X_sum]
      _ ≤ ∑ j ∈ range (L + 1), |X σ (link nets hnets j v)| +
          |X σ (v - proj nets hnets L v)| :=
          (abs_add_le _ _).trans (add_le_add (abs_sum_le_sum_abs _ _) le_rfl)
      _ ≤ _ := add_le_add (sum_le_sum fun j _ => hlink j) htail
  -- the supremum over `V`, for each sign vector
  have hsup : ∀ σ : Fin N → Bool,
      sSup ((fun v => (∑ s, sgn (σ s) * v s) ^ 2) '' V) ≤
        2 * (∑ j ∈ range (L + 1), w j) * (∑ j ∈ range (L + 1), Y j σ / w j) + 2 * T ^ 2 := by
    intro σ
    have hZ0 : 0 ≤ ∑ j ∈ range (L + 1), Real.sqrt (Y j σ) :=
      sum_nonneg fun j _ => Real.sqrt_nonneg _
    have hW : 0 < ∑ j ∈ range (L + 1), w j :=
      sum_pos (fun j _ => hw j) nonempty_range_add_one
    have hcs := sq_sum_div_le_sum_sq_div (range (L + 1)) (fun j => Real.sqrt (Y j σ))
      (g := w) fun j _ => hw j
    simp only [Real.sq_sqrt (hY0 _ σ)] at hcs
    rw [div_le_iff₀ hW] at hcs
    apply csSup_le (Set.Nonempty.image _ ⟨v₀, hv₀⟩)
    rintro _ ⟨v, hv, rfl⟩
    have h1 := hpt σ v hv
    have h2 : (∑ s, sgn (σ s) * v s) ^ 2 ≤
        (∑ j ∈ range (L + 1), Real.sqrt (Y j σ) + T) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith [sq_nonneg (∑ j ∈ range (L + 1), Real.sqrt (Y j σ) - T)]
  -- average over the sign vectors
  have hsumY : ∀ j ∈ range (L + 1), (∑ σ : Fin N → Bool, Y j σ / w j) ≤ n * (9 * CA * w j) := by
    intro j _
    have h := hEY j
    rw [div_le_iff₀ hn] at h
    rw [← sum_div, div_le_iff₀ (hw j)]
    nlinarith [hw j]
  have hT2 : T ^ 2 = N * (R / 2 ^ L) ^ 2 := by
    rw [hTdef, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  unfold radSupSq
  rw [← hndef, div_le_iff₀ hn]
  calc ∑ σ : Fin N → Bool, sSup ((fun v => (∑ s, sgn (σ s) * v s) ^ 2) '' V)
      ≤ ∑ σ : Fin N → Bool, (2 * (∑ j ∈ range (L + 1), w j) *
          (∑ j ∈ range (L + 1), Y j σ / w j) + 2 * T ^ 2) := sum_le_sum fun σ _ => hsup σ
    _ = 2 * (∑ j ∈ range (L + 1), w j) *
          (∑ j ∈ range (L + 1), ∑ σ : Fin N → Bool, Y j σ / w j) + n * (2 * T ^ 2) := by
        rw [sum_add_distrib, ← mul_sum, sum_comm, sum_const, card_univ, nsmul_eq_mul]
    _ ≤ 2 * (∑ j ∈ range (L + 1), w j) * (∑ j ∈ range (L + 1), n * (9 * CA * w j)) +
          n * (2 * T ^ 2) := by
        gcongr with j hj
        exact hsumY j hj
    _ = n * (18 * CA * (∑ j ∈ range (L + 1), w j) ^ 2 + 2 * T ^ 2) := by
        rw [← mul_sum, ← mul_sum]; ring
    _ ≤ n * ((72 * CA + 2) * (N * (R / 2 ^ L) ^ 2 + S ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ hn.le
        have hW0 : 0 ≤ ∑ j ∈ range (L + 1), w j :=
          (sum_pos (fun j _ => hw j) nonempty_range_add_one).le
        have hWs : (∑ j ∈ range (L + 1), w j) ^ 2 ≤ 4 * S ^ 2 := by
          nlinarith [hwsum]
        rw [hT2]
        have hNR : 0 ≤ (N : ℝ) * (R / 2 ^ L) ^ 2 := by positivity
        nlinarith [hWs, hCA, sq_nonneg S]
    _ = (72 * CA + 2) * (N * (R / 2 ^ L) ^ 2 + S ^ 2) * n := by ring

end CapCoreset

theorem solution : CapCoreset.DudleyInequality := CapCoreset.dudleyInequality

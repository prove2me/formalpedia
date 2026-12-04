-- Prove2me | solution 1 for QuadMatIneq.Stabilization.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T20:58:52.579136+00:00
-- url     : https://prove2.me/submissions/f81362bc-e58a-46ab-afa9-0c5418130053

import Mathlib
import Definitions.hex_76.hex_9f.Def_QuadMatIneq_Stabilization_QMI
import Theorems.hex_05.hex_a4.Thm_QuadMatIneq_Stabilization_lemma_4_1

open Matrix

namespace FinslerAux

variable {k : Type*} [Fintype k]

lemma quad_cont (A : Matrix k k ℝ) : Continuous fun x : k → ℝ => x ⬝ᵥ (A *ᵥ x) := by
  simp only [dotProduct, mulVec]
  fun_prop

lemma quad_smul (A : Matrix k k ℝ) (c : ℝ) (x : k → ℝ) :
    (c • x) ⬝ᵥ (A *ᵥ (c • x)) = c ^ 2 * (x ⬝ᵥ (A *ᵥ x)) := by
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring

lemma quad_comb (A : Matrix k k ℝ) (a b : ℝ) (x y : k → ℝ) :
    (a • x + b • y) ⬝ᵥ (A *ᵥ (a • x + b • y)) =
      a ^ 2 * (x ⬝ᵥ (A *ᵥ x)) + a * b * (x ⬝ᵥ (A *ᵥ y) + y ⬝ᵥ (A *ᵥ x)) +
        b ^ 2 * (y ⬝ᵥ (A *ᵥ y)) := by
  simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]; ring

lemma quad_neg (A : Matrix k k ℝ) (x : k → ℝ) :
    (-x) ⬝ᵥ (A *ᵥ (-x)) = x ⬝ᵥ (A *ᵥ x) := by simp [mulVec_neg]

lemma quad_negM (A : Matrix k k ℝ) (x : k → ℝ) :
    x ⬝ᵥ ((-A) *ᵥ x) = -(x ⬝ᵥ (A *ᵥ x)) := by simp [neg_mulVec]

lemma quad_sub_smul (A B : Matrix k k ℝ) (α : ℝ) (x : k → ℝ) :
    x ⬝ᵥ ((A - α • B) *ᵥ x) = x ⬝ᵥ (A *ᵥ x) - α * (x ⬝ᵥ (B *ᵥ x)) := by
  simp [sub_mulVec, dotProduct_sub, smul_mulVec]

lemma self_pos {x : k → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  simpa using (dotProduct_star_self_pos_iff (v := x)).2 hx

lemma unit_scale {x : k → ℝ} (hx : x ≠ 0) :
    ∃ c : ℝ, (c • x) ⬝ᵥ (c • x) = 1 ∧ c ^ 2 * (x ⬝ᵥ x) = 1 := by
  have hp := self_pos hx
  have h2 : (Real.sqrt (x ⬝ᵥ x))⁻¹ ^ 2 * (x ⬝ᵥ x) = 1 := by
    rw [inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  refine ⟨(Real.sqrt (x ⬝ᵥ x))⁻¹, ?_, h2⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  linear_combination h2

lemma isCompact_unit : IsCompact {x : k → ℝ | x ⬝ᵥ x = 1} := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_eq (by simp only [dotProduct]; fun_prop) continuous_const
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun x hx => ?_⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hx' : x ⬝ᵥ x = 1 := hx
    have : x i * x i ≤ x ⬝ᵥ x :=
      Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

lemma exists_eps (M : Matrix k k ℝ) (C : Set (k → ℝ)) (hC : IsClosed C)
    (hsc : ∀ x ∈ C, ∀ c : ℝ, c • x ∈ C)
    (h : ∀ x ∈ C, x ≠ 0 → 0 < x ⬝ᵥ (M *ᵥ x)) :
    ∃ ε > 0, ∀ x ∈ C, ε * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x) := by
  have hK : IsCompact (C ∩ {x : k → ℝ | x ⬝ᵥ x = 1}) := isCompact_unit.inter_left hC
  rcases (C ∩ {x : k → ℝ | x ⬝ᵥ x = 1}).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun x hx => ?_⟩
    by_cases hx0 : x = 0
    · simp [hx0]
    · exfalso
      obtain ⟨c, hc, -⟩ := unit_scale hx0
      have : c • x ∈ C ∩ {x : k → ℝ | x ⬝ᵥ x = 1} := ⟨hsc x hx c, hc⟩
      rw [he] at this; exact this
  · obtain ⟨x0, hx0, hmin⟩ := hK.exists_isMinOn hne (quad_cont M).continuousOn
    have hx0ne : x0 ≠ 0 := by
      rintro rfl; have := hx0.2; simp at this
    refine ⟨x0 ⬝ᵥ (M *ᵥ x0), h x0 hx0.1 hx0ne, fun x hx => ?_⟩
    by_cases hxz : x = 0
    · simp [hxz]
    obtain ⟨c, hc1, hc2⟩ := unit_scale hxz
    have hm := isMinOn_iff.mp hmin (c • x) ⟨hsc x hx c, hc1⟩
    rw [quad_smul] at hm
    have hs := self_pos hxz
    have e : c ^ 2 * (x ⬝ᵥ (M *ᵥ x)) * (x ⬝ᵥ x) = x ⬝ᵥ (M *ᵥ x) := by
      linear_combination (x ⬝ᵥ (M *ᵥ x)) * hc2
    nlinarith [mul_le_mul_of_nonneg_right hm hs.le]

lemma exists_t (M P : Matrix k k ℝ) (hP : ∀ x, 0 ≤ x ⬝ᵥ (P *ᵥ x))
    (h : ∀ x, x ≠ 0 → x ⬝ᵥ (P *ᵥ x) = 0 → 0 < x ⬝ᵥ (M *ᵥ x)) :
    ∃ t : ℝ, ∀ x, x ≠ 0 → 0 < x ⬝ᵥ (M *ᵥ x) + t * (x ⬝ᵥ (P *ᵥ x)) := by
  suffices hU : ∃ t : ℝ, ∀ x ∈ {x : k → ℝ | x ⬝ᵥ x = 1},
      0 < x ⬝ᵥ (M *ᵥ x) + t * (x ⬝ᵥ (P *ᵥ x)) by
    obtain ⟨t, ht⟩ := hU
    refine ⟨t, fun x hx => ?_⟩
    obtain ⟨c, hc1, -⟩ := unit_scale hx
    have := ht _ hc1
    rw [quad_smul, quad_smul] at this
    have h' : 0 < c ^ 2 * (x ⬝ᵥ (M *ᵥ x) + t * (x ⬝ᵥ (P *ᵥ x))) := by linarith
    exact pos_of_mul_pos_right h' (sq_nonneg c)
  have hKc : IsCompact ({x : k → ℝ | x ⬝ᵥ x = 1} ∩ {x | x ⬝ᵥ (M *ᵥ x) ≤ 0}) :=
    isCompact_unit.inter_right (isClosed_le (quad_cont M) continuous_const)
  rcases ({x : k → ℝ | x ⬝ᵥ x = 1} ∩ {x | x ⬝ᵥ (M *ᵥ x) ≤ 0}).eq_empty_or_nonempty with he | hne
  · refine ⟨0, fun x hx => ?_⟩
    simp only [zero_mul, add_zero]
    by_contra hneg
    push Not at hneg
    have : x ∈ {x : k → ℝ | x ⬝ᵥ x = 1} ∩ {x | x ⬝ᵥ (M *ᵥ x) ≤ 0} := ⟨hx, hneg⟩
    rw [he] at this; exact this
  · obtain ⟨x0, hx0, hmin⟩ := hKc.exists_isMinOn hne (quad_cont P).continuousOn
    obtain ⟨x1, -, hmin1⟩ :=
      isCompact_unit.exists_isMinOn ⟨x0, hx0.1⟩ (quad_cont M).continuousOn
    have hx0ne : x0 ≠ 0 := by
      rintro rfl; have := hx0.1; simp at this
    have hδ : 0 < x0 ⬝ᵥ (P *ᵥ x0) := by
      rcases (hP x0).lt_or_eq with h' | h'
      · exact h'
      · exact absurd hx0.2 (not_le.mpr (h x0 hx0ne h'.symm))
    have hm : x1 ⬝ᵥ (M *ᵥ x1) ≤ 0 := le_trans (isMinOn_iff.mp hmin1 x0 hx0.1) hx0.2
    refine ⟨(1 - x1 ⬝ᵥ (M *ᵥ x1)) / (x0 ⬝ᵥ (P *ᵥ x0)), fun x hx => ?_⟩
    have hmx := isMinOn_iff.mp hmin1 x hx
    have ht : (1 - x1 ⬝ᵥ (M *ᵥ x1)) / (x0 ⬝ᵥ (P *ᵥ x0)) * (x0 ⬝ᵥ (P *ᵥ x0)) =
        1 - x1 ⬝ᵥ (M *ᵥ x1) := div_mul_cancel₀ _ hδ.ne'
    have htpos : 0 ≤ (1 - x1 ⬝ᵥ (M *ᵥ x1)) / (x0 ⬝ᵥ (P *ᵥ x0)) :=
      div_nonneg (by linarith) hδ.le
    by_cases hfx : x ⬝ᵥ (M *ᵥ x) ≤ 0
    · have hpx := isMinOn_iff.mp hmin x ⟨hx, hfx⟩
      nlinarith [mul_le_mul_of_nonneg_left hpx htpos]
    · push Not at hfx
      nlinarith [mul_nonneg htpos (hP x)]

lemma dichotomy (A N : Matrix k k ℝ)
    (h0 : ∀ z, z ⬝ᵥ (N *ᵥ z) = 0 → 0 ≤ z ⬝ᵥ (A *ᵥ z)) :
    (∀ x, 0 ≤ x ⬝ᵥ (N *ᵥ x) → 0 ≤ x ⬝ᵥ (A *ᵥ x)) ∨
      (∀ x, x ⬝ᵥ (N *ᵥ x) ≤ 0 → 0 ≤ x ⬝ᵥ (A *ᵥ x)) := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨x, hgx, hfx⟩, ⟨y0, hgy, hfy0⟩⟩ := hc
  have hgx' : 0 < x ⬝ᵥ (N *ᵥ x) :=
    lt_of_le_of_ne hgx (fun he => absurd (h0 x he.symm) (not_le.mpr hfx))
  have hgy' : y0 ⬝ᵥ (N *ᵥ y0) < 0 :=
    lt_of_le_of_ne hgy (fun he => absurd (h0 y0 he) (not_le.mpr hfy0))
  obtain ⟨y, hgy2, hfy, hb⟩ : ∃ y, y ⬝ᵥ (N *ᵥ y) < 0 ∧ y ⬝ᵥ (A *ᵥ y) < 0 ∧
      x ⬝ᵥ (A *ᵥ y) + y ⬝ᵥ (A *ᵥ x) ≤ 0 := by
    by_cases hb : x ⬝ᵥ (A *ᵥ y0) + y0 ⬝ᵥ (A *ᵥ x) ≤ 0
    · exact ⟨y0, hgy', hfy0, hb⟩
    · refine ⟨-y0, by rwa [quad_neg], by rwa [quad_neg], ?_⟩
      simp only [mulVec_neg, dotProduct_neg, neg_dotProduct]; linarith
  set gx := x ⬝ᵥ (N *ᵥ x)
  set gy := y ⬝ᵥ (N *ᵥ y)
  set cN := x ⬝ᵥ (N *ᵥ y) + y ⬝ᵥ (N *ᵥ x)
  have hφc : ContinuousOn (fun s : ℝ => (1 - s) ^ 2 * gx + (1 - s) * s * cN + s ^ 2 * gy)
      (Set.Icc 0 1) := by fun_prop
  have h0mem : (0 : ℝ) ∈ Set.Icc ((fun s : ℝ => (1 - s) ^ 2 * gx + (1 - s) * s * cN + s ^ 2 * gy) 1)
      ((fun s : ℝ => (1 - s) ^ 2 * gx + (1 - s) * s * cN + s ^ 2 * gy) 0) :=
    ⟨by simp; linarith, by simp; linarith⟩
  obtain ⟨s, ⟨hs0, hs1⟩, hφs⟩ := intermediate_value_Icc' zero_le_one hφc h0mem
  have hz := h0 ((1 - s) • x + s • y) (by rw [quad_comb]; exact hφs)
  rw [quad_comb] at hz
  have hst : 0 ≤ (1 - s) * s := mul_nonneg (by linarith) hs0
  have hb' : (1 - s) * s * (x ⬝ᵥ (A *ᵥ y) + y ⬝ᵥ (A *ᵥ x)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hst hb
  rcases le_or_gt s (1 / 2) with hs | hs
  · have : (1 - s) ^ 2 * (x ⬝ᵥ (A *ᵥ x)) ≤ (1 / 4) * (x ⬝ᵥ (A *ᵥ x)) :=
      mul_le_mul_of_nonpos_right (by nlinarith) hfx.le
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) hfy.le]
  · have : s ^ 2 * (y ⬝ᵥ (A *ᵥ y)) ≤ (1 / 4) * (y ⬝ᵥ (A *ᵥ y)) :=
      mul_le_mul_of_nonpos_right (by nlinarith) hfy.le
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (1 - s)) hfx.le]

open Unitary in
lemma quad_nonpos_of_eigen [DecidableEq k] (A : Matrix k k ℝ) (hA : A.IsHermitian)
    (h : ¬ ∃ i, 0 < hA.eigenvalues i) : (-A).PosSemidef := by
  push Not at h
  have hspec := hA.spectral_theorem
  have : -A = conjStarAlgAut ℝ _ hA.eigenvectorUnitary
      (diagonal (-(RCLike.ofReal ∘ hA.eigenvalues))) := by
    rw [show (-(RCLike.ofReal ∘ hA.eigenvalues) : k → ℝ) =
        fun i => -(RCLike.ofReal ∘ hA.eigenvalues) i from rfl, ← diagonal_neg, map_neg, ← hspec]
  rw [this]
  simp [isUnit_coe.posSemidef_star_right_conjugate_iff, posSemidef_diagonal_iff, h]

lemma herm_sub (M N : Matrix k k ℝ) (hM : M.IsHermitian) (hN : N.IsHermitian) (α : ℝ) :
    (M - α • N).IsHermitian := hM.sub (hN.smul (IsSelfAdjoint.all α))

end FinslerAux

open FinslerAux in
theorem solution {k : Type*} [Fintype k] [DecidableEq k]
    (M N : Matrix k k ℝ) (hM : M.IsHermitian) (hN : N.IsHermitian) :
    (∀ x : k → ℝ, x ≠ 0 → x ⬝ᵥ (N *ᵥ x) = 0 → 0 < x ⬝ᵥ (M *ᵥ x)) ↔
      ∃ α : ℝ, (M - α • N).PosDef := by
  constructor
  · intro H
    obtain ⟨ε, hε, hεC⟩ := exists_eps M {x | x ⬝ᵥ (N *ᵥ x) = 0}
      (isClosed_eq (quad_cont N) continuous_const)
      (fun x hx c => by simp only [Set.mem_setOf_eq, quad_smul] at hx ⊢; rw [hx, mul_zero])
      (fun x hx hx0 => H x hx0 hx)
    have hM' : (M - ε • (1 : Matrix k k ℝ)).IsHermitian := herm_sub M 1 hM isHermitian_one ε
    have key : ∀ α : ℝ, (M - ε • (1 : Matrix k k ℝ) - α • N).PosSemidef →
        (M - α • N).PosDef := by
      intro α hα
      have e : M - α • N = (M - ε • (1 : Matrix k k ℝ) - α • N) + ε • (1 : Matrix k k ℝ) := by
        abel
      rw [e]
      exact PosDef.posSemidef_add hα (PosDef.one.smul hε)
    have h0 : ∀ z, z ⬝ᵥ (N *ᵥ z) = 0 → 0 ≤ z ⬝ᵥ ((M - ε • (1 : Matrix k k ℝ)) *ᵥ z) := by
      intro z hz
      rw [quad_sub_smul, one_mulVec]
      linarith [hεC z hz]
    by_cases h1 : ∃ i, 0 < hN.eigenvalues i
    · by_cases h2 : ∃ i, 0 < hN.neg.eigenvalues i
      · rcases dichotomy _ N h0 with hA | hB
        · obtain ⟨α, -, hα⟩ :=
            (QuadMatIneq.Stabilization.lemma_4_1 _ N hM' hN h1).mp hA
          exact ⟨α, key α hα⟩
        · obtain ⟨α, -, hα⟩ :=
            (QuadMatIneq.Stabilization.lemma_4_1 _ (-N) hM' hN.neg h2).mp
              (fun x hx => hB x (by rw [quad_negM] at hx; linarith))
          refine ⟨-α, key (-α) ?_⟩
          simpa [neg_smul, smul_neg] using hα
      · have hpsd := quad_nonpos_of_eigen (-N) hN.neg h2
        rw [neg_neg] at hpsd
        obtain ⟨t, ht⟩ := exists_t M N (fun x => by simpa using hpsd.dotProduct_mulVec_nonneg x)
          (fun x hx h0 => H x hx h0)
        refine ⟨-t, PosDef.of_dotProduct_mulVec_pos (herm_sub M N hM hN _) fun x hx => ?_⟩
        rw [star_trivial, quad_sub_smul]
        have := ht x hx
        linarith
    · have hpsd := quad_nonpos_of_eigen N hN h1
      obtain ⟨t, ht⟩ := exists_t M (-N) (fun x => by simpa using hpsd.dotProduct_mulVec_nonneg x)
        (fun x hx h0 => H x hx (by rw [quad_negM] at h0; linarith))
      refine ⟨t, PosDef.of_dotProduct_mulVec_pos (herm_sub M N hM hN _) fun x hx => ?_⟩
      rw [star_trivial, quad_sub_smul]
      have := ht x hx
      rw [quad_negM] at this
      linarith
  · rintro ⟨α, hα⟩ x hx hgx
    have := hα.dotProduct_mulVec_pos hx
    rw [star_trivial, quad_sub_smul, hgx] at this
    linarith

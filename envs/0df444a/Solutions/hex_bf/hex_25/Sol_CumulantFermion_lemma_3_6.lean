-- Prove2me | solution 1 for CumulantFermion.lemma_3_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:51:09.471391+00:00
-- url     : https://prove2.me/submissions/13734a5e-f3c4-440f-bf2c-25f5f727f6e9

import Definitions.hex_af.hex_3d.Def_CumulantFermion_Green
import Theorems.hex_4e.hex_03.Thm_CumulantFermion_lemma_4_10

set_option autoImplicit false

noncomputable section

open Matrix

open CumulantFermion

namespace L36Aux

lemma commute_inv' {Ω : Type} [Fintype Ω] [DecidableEq Ω] {A B : Matrix Ω Ω ℂ}
    (h : A * B = B * A) : A * B⁻¹ = B⁻¹ * A := by
  by_cases hB : IsUnit B.det
  · have h1 : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hB
    have h2 : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hB
    calc A * B⁻¹ = B⁻¹ * B * A * B⁻¹ := by rw [h1, Matrix.one_mul]
      _ = B⁻¹ * (B * A) * B⁻¹ := by simp only [Matrix.mul_assoc]
      _ = B⁻¹ * (A * B) * B⁻¹ := by rw [h]
      _ = B⁻¹ * A * (B * B⁻¹) := by simp only [Matrix.mul_assoc]
      _ = B⁻¹ * A := by rw [h2, Matrix.mul_one]
  · rw [Matrix.nonsing_inv_apply_not_isUnit B hB]; simp

lemma real_smul_herm {Ω : Type} {h : Matrix Ω Ω ℂ} (hh : h.IsHermitian) (c : ℝ) :
    ((c : ℂ) • h).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, hh.eq]
  congr 1
  simp

/-- `e^{a h} (1 + e^{b h})^{-1}` is Hermitian for real `a, b` and Hermitian `h`. -/
lemma expInv_herm {Ω : Type} [Fintype Ω] [DecidableEq Ω] {h : Matrix Ω Ω ℂ} (hh : h.IsHermitian)
    (a b : ℝ) :
    (NormedSpace.exp ((a : ℂ) • h) * (1 + NormedSpace.exp ((b : ℂ) • h))⁻¹).IsHermitian := by
  have hA : (NormedSpace.exp ((a : ℂ) • h)).IsHermitian := (real_smul_herm hh a).exp
  have hB : (1 + NormedSpace.exp ((b : ℂ) • h)).IsHermitian :=
    Matrix.isHermitian_one.add (real_smul_herm hh b).exp
  have hcomm : NormedSpace.exp ((a : ℂ) • h) * (1 + NormedSpace.exp ((b : ℂ) • h)) =
      (1 + NormedSpace.exp ((b : ℂ) • h)) * NormedSpace.exp ((a : ℂ) • h) := by
    have hc : Commute ((a : ℂ) • h) ((b : ℂ) • h) :=
      ((Commute.refl h).smul_left (a : ℂ)).smul_right (b : ℂ)
    have hce : Commute (NormedSpace.exp ((a : ℂ) • h)) (NormedSpace.exp ((b : ℂ) • h)) := hc.exp
    exact ((Commute.one_right _).add_right hce).eq
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, hB.inv.eq, hA.eq]
  exact (commute_inv' hcomm).symm

lemma greenMat_herm {Ω : Type} [Fintype Ω] [DecidableEq Ω] (h : Matrix Ω Ω ℂ)
    (hh : h.IsHermitian) (β t : ℝ) : (greenMat β h t).IsHermitian := by
  unfold greenMat
  split_ifs
  · have := expInv_herm hh (-t) β
    push_cast at this
    exact this.neg
  · have := expInv_herm hh (-t) (-β)
    push_cast at this
    exact this

lemma count_sum {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Fintype ι]
    (m : ι → ℕ) (φ : ∀ p, Fin (m p) → Ω) (hφ : ∀ p, Function.Injective (φ p))
    (w : ι → ℝ) (f : Ω → ℝ) :
    ∑ p, w p * ∑ k, f (φ p k) =
      ∑ x, f x * ∑ p ∈ Finset.univ.filter (fun p => ∃ k, φ p k = x), w p := by
  have h1 : ∀ p, ∑ k, f (φ p k) = ∑ x, if ∃ k, φ p k = x then f x else 0 := by
    intro p
    rw [← Finset.sum_filter]
    have : Finset.univ.filter (fun x => ∃ k, φ p k = x) = Finset.univ.image (φ p) := by
      ext x; simp
    rw [this, Finset.sum_image (fun a _ b _ hab => hφ p hab)]
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> ring

end L36Aux

open L36Aux in
theorem solution {Ω : Type} [Fintype Ω] [DecidableEq Ω] (h : Matrix Ω Ω ℂ) (hh : h.IsHermitian)
    (β : ℝ) (hβ : 0 ≤ β) {ι : Type} [Fintype ι] (P : ι → Term Ω) (v : ι → ℂ) (M : ℕ)
    (hm : ∀ p, 1 ≤ (P p).m) (hM : ∀ p, (P p).m ≤ M) (hdist : ∀ p, (P p).DistinctIdx)
    (Lg LV : ℝ) (hg : IsLgSummable β h Lg) (hV : IsLVSummable P v LV) (ps : ι) (τ τs : ℝ)
    (hτ : τ ∈ Set.Icc 0 β) (hτs : τs ∈ Set.Icc 0 β) :
    ∑ p, ‖v p‖ * Mamp β h τ τs (P p) (P ps) ≤ M * LV * Lg := by
  obtain ⟨hgreen, -⟩ := lemma_4_10 h hh β hβ
  have hsym : ∀ t a b, ‖green β h t a b‖ = ‖green β h t b a‖ := by
    intro t a b
    rw [hgreen, hgreen, ← (greenMat_herm h hh β t).apply a b, norm_star]
  have ht1 : τ - τs ∈ Set.Icc (-β) β := by
    constructor <;> linarith [hτ.1, hτ.2, hτs.1, hτs.2]
  have ht2 : τs - τ ∈ Set.Icc (-β) β := by
    constructor <;> linarith [hτ.1, hτ.2, hτs.1, hτs.2]
  -- the mode set is nonempty, hence `L_V, L_g ≥ 0`
  have x0 : Ω := (P ps).plus ⟨0, hm ps⟩
  have hLV : 0 ≤ LV := by
    have := hV.1 x0
    have h0 : 0 ≤ ∑ p ∈ Finset.univ.filter (fun p => ∃ k, (P p).minus k = x0), ‖v p‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hLg : 0 ≤ Lg := by
    have := hg 0 ⟨by linarith, hβ⟩ x0
    have h0 : 0 ≤ ∑ b, ‖green β h 0 x0 b‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  -- reorganize the sum by the slots `l` of `P*`
  have expand : ∑ p, ‖v p‖ * Mamp β h τ τs (P p) (P ps) =
      ∑ l : Fin (P ps).m,
        (∑ p, ‖v p‖ * ∑ k, ‖green β h (τ - τs) ((P p).minus k) ((P ps).plus l)‖ +
         ∑ p, ‖v p‖ * ∑ k, ‖green β h (τs - τ) ((P ps).minus l) ((P p).plus k)‖) := by
    unfold Mamp
    have hsw : ∀ (F : ∀ p, Fin (P p).m → Fin (P ps).m → ℝ),
        ∑ p, ∑ k, ∑ l, F p k l = ∑ l, ∑ p, ∑ k, F p k l := by
      intro F
      rw [← Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
    simp_rw [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    congr 1
    · exact hsw _
    · exact hsw _
  rw [expand]
  have hbound : ∀ l : Fin (P ps).m,
      ∑ p, ‖v p‖ * ∑ k, ‖green β h (τ - τs) ((P p).minus k) ((P ps).plus l)‖ +
        ∑ p, ‖v p‖ * ∑ k, ‖green β h (τs - τ) ((P ps).minus l) ((P p).plus k)‖ ≤ LV * Lg := by
    intro l
    have hA : ∑ p, ‖v p‖ * ∑ k, ‖green β h (τ - τs) ((P p).minus k) ((P ps).plus l)‖ ≤
        LV / 2 * Lg := by
      rw [count_sum (fun p => (P p).m) (fun p => (P p).minus) (fun p => (hdist p).2)
        (fun p => ‖v p‖) (fun x => ‖green β h (τ - τs) x ((P ps).plus l)‖)]
      calc ∑ x, ‖green β h (τ - τs) x ((P ps).plus l)‖ *
            ∑ p ∈ Finset.univ.filter (fun p => ∃ k, (P p).minus k = x), ‖v p‖
          ≤ ∑ x, ‖green β h (τ - τs) x ((P ps).plus l)‖ * (LV / 2) := by
            refine Finset.sum_le_sum fun x _ => ?_
            exact mul_le_mul_of_nonneg_left (hV.1 x) (norm_nonneg _)
        _ = LV / 2 * ∑ x, ‖green β h (τ - τs) ((P ps).plus l) x‖ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [hsym]; ring
        _ ≤ LV / 2 * Lg := by
            exact mul_le_mul_of_nonneg_left (hg _ ht1 _) (by linarith)
    have hB : ∑ p, ‖v p‖ * ∑ k, ‖green β h (τs - τ) ((P ps).minus l) ((P p).plus k)‖ ≤
        LV / 2 * Lg := by
      rw [count_sum (fun p => (P p).m) (fun p => (P p).plus) (fun p => (hdist p).1)
        (fun p => ‖v p‖) (fun y => ‖green β h (τs - τ) ((P ps).minus l) y‖)]
      calc ∑ y, ‖green β h (τs - τ) ((P ps).minus l) y‖ *
            ∑ p ∈ Finset.univ.filter (fun p => ∃ k, (P p).plus k = y), ‖v p‖
          ≤ ∑ y, ‖green β h (τs - τ) ((P ps).minus l) y‖ * (LV / 2) := by
            refine Finset.sum_le_sum fun y _ => ?_
            exact mul_le_mul_of_nonneg_left (hV.2 y) (norm_nonneg _)
        _ = LV / 2 * ∑ y, ‖green β h (τs - τ) ((P ps).minus l) y‖ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            ring
        _ ≤ LV / 2 * Lg := by
            exact mul_le_mul_of_nonneg_left (hg _ ht2 _) (by linarith)
    linarith
  calc ∑ l : Fin (P ps).m,
        (∑ p, ‖v p‖ * ∑ k, ‖green β h (τ - τs) ((P p).minus k) ((P ps).plus l)‖ +
         ∑ p, ‖v p‖ * ∑ k, ‖green β h (τs - τ) ((P ps).minus l) ((P p).plus k)‖)
      ≤ ∑ _l : Fin (P ps).m, LV * Lg := Finset.sum_le_sum fun l _ => hbound l
    _ = ((P ps).m : ℝ) * (LV * Lg) := by simp
    _ ≤ (M : ℝ) * (LV * Lg) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hM ps) (mul_nonneg hLV hLg)
    _ = M * LV * Lg := by ring

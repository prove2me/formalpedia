-- Prove2me | solution 1 for ObfArbQC.lemma_3_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:22:58.775969+00:00
-- url     : https://prove2.me/submissions/1a4698e1-5e90-452b-adeb-c66914e67694

import Mathlib
import Definitions.hex_50.hex_57.Def_ObfArbQC_Prelim_Quantum

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

open ObfArbQC
open QAlgorithms.Complexity QAdvFew.PoQOracle.Supplement MeasureTheory

namespace Lemma38Aux

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma l2_nonneg (v : ι → ℂ) : 0 ≤ l2 v := Real.sqrt_nonneg _

lemma l2_sq (v : ι → ℂ) : l2 v ^ 2 = ∑ i, ‖v i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))

lemma l2_zero : l2 (0 : ι → ℂ) = 0 := by
  unfold l2; simp

lemma l2_smul (c : ℂ) (v : ι → ℂ) : l2 (c • v) = ‖c‖ * l2 v := by
  unfold l2
  have : ∑ i, ‖(c • v) i‖ ^ 2 = ‖c‖ ^ 2 * ∑ i, ‖v i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [Pi.smul_apply, norm_mul, mul_pow]
  rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

lemma eq_zero_of_l2_eq_zero {v : ι → ℂ} (h : l2 v = 0) : v = 0 := by
  have h2 : ∑ i, ‖v i‖ ^ 2 = 0 := by rw [← l2_sq, h]; ring
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖v j‖)).mp h2 i
    (Finset.mem_univ i)
  simpa using this

/-- Cauchy–Schwarz for finite sums of complex numbers. -/
lemma norm_sum_mul_le {α : Type*} (s : Finset α) (a b : α → ℂ) :
    ‖∑ i ∈ s, a i * b i‖ ≤
      Real.sqrt (∑ i ∈ s, ‖a i‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖b i‖ ^ 2) := by
  calc ‖∑ i ∈ s, a i * b i‖ ≤ ∑ i ∈ s, ‖a i * b i‖ := norm_sum_le _ _
    _ = ∑ i ∈ s, ‖a i‖ * ‖b i‖ := by simp [norm_mul]
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt s _ _

lemma opNorm_set_bdd (A : Matrix κ ι ℂ) :
    BddAbove {r : ℝ | ∃ v : ι → ℂ, l2 v ≤ 1 ∧ r = l2 (A *ᵥ v)} := by
  refine ⟨Real.sqrt (∑ k, ∑ i, ‖A k i‖ ^ 2), ?_⟩
  rintro r ⟨v, hv, rfl⟩
  unfold l2
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum (fun k _ => ?_)
  have hcs : ‖(A *ᵥ v) k‖ ≤ Real.sqrt (∑ i, ‖A k i‖ ^ 2) * l2 v := by
    have := norm_sum_mul_le Finset.univ (fun i => A k i) v
    simpa [Matrix.mulVec, dotProduct, l2] using this
  have h1 : ‖(A *ᵥ v) k‖ ≤ Real.sqrt (∑ i, ‖A k i‖ ^ 2) := by
    refine hcs.trans ?_
    calc Real.sqrt (∑ i, ‖A k i‖ ^ 2) * l2 v ≤ Real.sqrt (∑ i, ‖A k i‖ ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _)
      _ = _ := mul_one _
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rwa [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))] at h2

lemma opNorm_nonneg (A : Matrix κ ι ℂ) : 0 ≤ opNorm A := by
  unfold opNorm
  refine le_csSup (opNorm_set_bdd A) ⟨0, ?_, ?_⟩
  · rw [l2_zero]; exact zero_le_one
  · rw [Matrix.mulVec_zero, l2_zero]

lemma l2_mulVec_le (A : Matrix κ ι ℂ) (v : ι → ℂ) : l2 (A *ᵥ v) ≤ opNorm A * l2 v := by
  by_cases h : l2 v = 0
  · rw [eq_zero_of_l2_eq_zero h, Matrix.mulVec_zero, l2_zero, l2_zero, mul_zero]
  · have hpos : 0 < l2 v := lt_of_le_of_ne (l2_nonneg v) (Ne.symm h)
    set c : ℂ := ((l2 v : ℝ) : ℂ)⁻¹ with hc
    have hcn : ‖c‖ = (l2 v)⁻¹ := by
      rw [hc, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    have hu : l2 (c • v) ≤ 1 := by
      rw [l2_smul, hcn, inv_mul_cancel₀ h]
    have hle : l2 (A *ᵥ (c • v)) ≤ opNorm A := by
      unfold opNorm
      exact le_csSup (opNorm_set_bdd A) ⟨c • v, hu, rfl⟩
    rw [Matrix.mulVec_smul, l2_smul, hcn] at hle
    rw [inv_mul_le_iff₀ hpos] at hle
    linarith [hle]

end Lemma38Aux

open Lemma38Aux in
/-- The main estimate: `‖O^{T₂} v‖ ≤ d ‖O‖ ‖v‖` for every vector `v`. -/
lemma partialTranspose2_mulVec_le (d : ℕ) (O : Op (Fin d × Fin d)) (v : Fin d × Fin d → ℂ) :
    l2 (partialTranspose2 O *ᵥ v) ≤ (d : ℝ) * opNorm O * l2 v := by
  set w : Fin d × Fin d → ℂ := partialTranspose2 O *ᵥ v with hw
  -- the auxiliary vectors `V x y = e_x ⊗ v(·, y)`
  set V : Fin d → Fin d → (Fin d × Fin d → ℂ) :=
    fun x y q => if q.2 = x then v (q.1, y) else 0 with hV
  set α : Fin d → ℝ := fun x => Real.sqrt (∑ a, ‖w (a, x)‖ ^ 2) with hα
  set β : Fin d → ℝ := fun y => Real.sqrt (∑ c, ‖v (c, y)‖ ^ 2) with hβ
  have hα0 : ∀ x, 0 ≤ α x := fun x => Real.sqrt_nonneg _
  have hβ0 : ∀ y, 0 ≤ β y := fun y => Real.sqrt_nonneg _
  -- (F1) `w (a, x) = Σ_y (O V x y) (a, y)`
  have hF1 : ∀ a x, w (a, x) = ∑ y, (O *ᵥ V x y) (a, y) := by
    intro a x
    simp only [hw, hV, Matrix.mulVec, dotProduct, partialTranspose2, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Finset.sum_eq_single x]
    · simp
    · intro e _ he; simp [he]
    · intro h; exact absurd (Finset.mem_univ x) h
  -- (F2) `‖V x y‖ = β y`
  have hF2 : ∀ x y, l2 (V x y) = β y := by
    intro x y
    simp only [l2, hβ, hV, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Finset.sum_eq_single x]
    · simp
    · intro e _ he; simp [he]
    · intro h; exact absurd (Finset.mem_univ x) h
  -- (F3) the `y`-slice of `O V x y` has norm at most `‖O‖ β y`
  have hF3 : ∀ x y, Real.sqrt (∑ a, ‖(O *ᵥ V x y) (a, y)‖ ^ 2) ≤ opNorm O * β y := by
    intro x y
    refine le_trans ?_ ((l2_mulVec_le O (V x y)).trans_eq (by rw [hF2]))
    unfold l2
    apply Real.sqrt_le_sqrt
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum (fun a _ => ?_)
    exact Finset.single_le_sum (f := fun b => ‖(O *ᵥ V x y) (a, b)‖ ^ 2)
      (fun b _ => sq_nonneg _) (Finset.mem_univ y)
  -- (F4) `‖w‖² = Σ_x α_x²` and `‖v‖² = Σ_y β_y²`
  have hF4 : l2 w ^ 2 = ∑ x, α x ^ 2 := by
    rw [l2_sq, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [hα]; dsimp only
    rw [Real.sq_sqrt (Finset.sum_nonneg (fun a _ => sq_nonneg _))]
  have hF5 : l2 v ^ 2 = ∑ y, β y ^ 2 := by
    rw [l2_sq, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [hβ]; dsimp only
    rw [Real.sq_sqrt (Finset.sum_nonneg (fun a _ => sq_nonneg _))]
  -- (F6) `Σ_x α_x ≤ √d ‖w‖` and `Σ_y β_y ≤ √d ‖v‖`
  have hsum_le : ∀ (f : Fin d → ℝ) (u : Fin d × Fin d → ℂ), l2 u ^ 2 = ∑ x, f x ^ 2 →
      ∑ x, f x ≤ Real.sqrt d * l2 u := by
    intro f u hfu
    have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ => (1 : ℝ)) f
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at this
    rwa [← hfu, Real.sqrt_sq (l2_nonneg u)] at this
  have hF6 := hsum_le α w hF4
  have hF7 := hsum_le β v hF5
  -- `‖w‖² = |⟨w, w⟩|`, then expand the second factor
  have hnormsq : l2 w ^ 2 = ‖∑ p, star (w p) * w p‖ := by
    have : ∑ p, star (w p) * w p = ((∑ p, ‖w p‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl (fun p _ => ?_)
      exact Complex.conj_mul' (w p)
    rw [this, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg (fun p _ => sq_nonneg _)), l2_sq]
  have hexpand : ∑ p, star (w p) * w p =
      ∑ x, ∑ y, ∑ a, star (w (a, x)) * (O *ᵥ V x y) (a, y) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [hF1 a x, Finset.mul_sum]
  have hbound : l2 w ^ 2 ≤ (d : ℝ) * opNorm O * l2 w * l2 v := by
    rw [hnormsq, hexpand]
    have hO := opNorm_nonneg O
    calc ‖∑ x, ∑ y, ∑ a, star (w (a, x)) * (O *ᵥ V x y) (a, y)‖
        ≤ ∑ x, ∑ y, ‖∑ a, star (w (a, x)) * (O *ᵥ V x y) (a, y)‖ := by
          refine (norm_sum_le _ _).trans ?_
          exact Finset.sum_le_sum (fun x _ => norm_sum_le _ _)
      _ ≤ ∑ x, ∑ y, α x * (opNorm O * β y) := by
          refine Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => ?_))
          refine (norm_sum_mul_le Finset.univ _ _).trans ?_
          have h1 : Real.sqrt (∑ a, ‖star (w (a, x))‖ ^ 2) = α x := by
            simp [hα, norm_star]
          rw [h1]
          exact mul_le_mul_of_nonneg_left (hF3 x y) (hα0 x)
      _ = opNorm O * ((∑ x, α x) * (∑ y, β y)) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          ring
      _ ≤ opNorm O * ((Real.sqrt d * l2 w) * (Real.sqrt d * l2 v)) := by
          refine mul_le_mul_of_nonneg_left ?_ hO
          exact mul_le_mul hF6 hF7 (Finset.sum_nonneg (fun y _ => hβ0 y))
            (mul_nonneg (Real.sqrt_nonneg _) (l2_nonneg w))
      _ = (d : ℝ) * opNorm O * l2 w * l2 v := by
          have hd : Real.sqrt d * Real.sqrt d = (d : ℝ) :=
            Real.mul_self_sqrt (Nat.cast_nonneg d)
          calc opNorm O * ((Real.sqrt d * l2 w) * (Real.sqrt d * l2 v))
              = opNorm O * ((Real.sqrt d * Real.sqrt d) * l2 w * l2 v) := by ring
            _ = (d : ℝ) * opNorm O * l2 w * l2 v := by rw [hd]; ring
  by_cases hw0 : l2 w = 0
  · rw [hw0]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (opNorm_nonneg O)) (l2_nonneg v)
  · have hwpos : 0 < l2 w := lt_of_le_of_ne (l2_nonneg w) (Ne.symm hw0)
    have : l2 w * l2 w ≤ ((d : ℝ) * opNorm O * l2 v) * l2 w := by
      nlinarith [hbound]
    exact le_of_mul_le_mul_right this hwpos

open Lemma38Aux in
/-- **Lemma 3.8** (arXiv:2601.08969v2, p. 15): for every operator `O` on `(ℂ^d)^{⊗2}`,
`‖O^{T₂}‖_op ≤ d · ‖O‖_op`. -/
theorem solution (d : ℕ) (O : Op (Fin d × Fin d)) :
    opNorm (partialTranspose2 O) ≤ (d : ℝ) * opNorm O := by
  unfold opNorm
  apply csSup_le
  · exact ⟨_, 0, by rw [l2_zero]; exact zero_le_one, rfl⟩
  · rintro r ⟨v, hv, rfl⟩
    have h := partialTranspose2_mulVec_le d O v
    have hO : 0 ≤ (d : ℝ) * opNorm O := mul_nonneg (Nat.cast_nonneg d) (opNorm_nonneg O)
    unfold opNorm at hO h
    calc l2 (partialTranspose2 O *ᵥ v) ≤ (d : ℝ) * sSup {r : ℝ | ∃ v : Fin d × Fin d → ℂ,
          l2 v ≤ 1 ∧ r = l2 (O *ᵥ v)} * l2 v := h
      _ ≤ (d : ℝ) * sSup {r : ℝ | ∃ v : Fin d × Fin d → ℂ, l2 v ≤ 1 ∧ r = l2 (O *ᵥ v)} * 1 :=
          mul_le_mul_of_nonneg_left hv hO
      _ = _ := mul_one _

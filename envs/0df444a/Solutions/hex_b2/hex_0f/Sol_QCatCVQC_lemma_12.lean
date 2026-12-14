-- Prove2me | solution 1 for QCatCVQC.lemma_12
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:08:22.535425+00:00
-- url     : https://prove2.me/submissions/564b1ee2-3f09-4fb8-a74f-aebef05d160e

import Mathlib
import Definitions.hex_e8.hex_02.Def_QCatCVQC_Repair_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

open QCatCVQC
open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

namespace P2M_b20f56f4

lemma complete {ι K : Type} [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K]
    (f : K → ι → ℂ) (hf : OrthonormalFam f) (hc : Fintype.card K = Fintype.card ι) :
    ∑ k, proj (f k) = 1 := by
  let F : Matrix ι K ℂ := Matrix.of fun i k => f k i
  have h1 : Fᴴ * F = 1 := by
    ext k l
    have := hf k l
    simpa [F, Matrix.mul_apply, Matrix.one_apply, dotProduct] using this
  have h2 : F * Fᴴ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hc)).mp h1
  rw [← h2]
  ext i j
  simp [F, Matrix.mul_apply, proj, Matrix.vecMulVec_apply, Matrix.sum_apply]

lemma proj_smul {ι : Type} (z : ℂ) (x : ι → ℂ) :
    proj (z • x) = ((‖z‖ ^ 2 : ℝ) : ℂ) • proj x := by
  have h : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
    rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj]
  rw [h]
  ext i k
  simp [proj, Matrix.vecMulVec_apply]
  ring

end P2M_b20f56f4

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (PA PB : Matrix ι ι ℂ)
    (hA : IsProjector PA) (hB : IsProjector PB) (Jd : JordanData PA PB) :
    PB * PA * PB =
      (letI := Jd.f2; ∑ j : Jd.J2, ((‖star (Jd.b1 j) ⬝ᵥ Jd.a1 j‖ ^ 2 : ℝ) : ℂ) • proj (Jd.b1 j)) +
      (letI := Jd.f1; ∑ j : Jd.J1, if Jd.aOne j = true ∧ Jd.bOne j = true then proj (Jd.v j) else 0) := by
  letI := Jd.f1; letI := Jd.f2; letI := Jd.d1; letI := Jd.d2
  have hcard : Fintype.card (Jd.J1 ⊕ (Jd.J2 ⊕ Jd.J2)) = Fintype.card ι := by
    rw [Fintype.card_sum, Fintype.card_sum, ← Jd.span]; ring
  have hcomp := P2M_b20f56f4.complete _ Jd.orth hcard
  have hA1 : ∀ j, PA *ᵥ Jd.a1 j = Jd.a1 j := fun j => (Jd.actA2 j).1
  have hA0 : ∀ j, PA *ᵥ Jd.a0 j = 0 := fun j => (Jd.actA2 j).2
  have hPA : PA = (∑ j : Jd.J1, if Jd.aOne j then proj (Jd.v j) else 0) +
      ∑ j : Jd.J2, proj (Jd.a1 j) := by
    conv_lhs => rw [← mul_one PA, ← hcomp]
    rw [Finset.mul_sum, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, proj, Matrix.mul_vecMulVec, hA1, hA0,
      Matrix.zero_vecMulVec, Finset.sum_const_zero, add_zero]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Jd.actA1 j]
    split_ifs <;> simp
  have hconj : ∀ x : ι → ℂ, PB * proj x * PB = proj (PB *ᵥ x) := by
    intro x
    simp only [proj, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec, hB.1]
  have hPBa1 : ∀ j, PB *ᵥ Jd.a1 j = (star (Jd.b1 j) ⬝ᵥ Jd.a1 j) • Jd.b1 j := by
    intro j
    obtain ⟨c, hb1, hb0⟩ := Jd.inPlane j
    have o := Jd.orth
    have haa11 : star (Jd.a1 j) ⬝ᵥ Jd.a1 j = 1 := by
      simpa using o (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl j))
    have haa00 : star (Jd.a0 j) ⬝ᵥ Jd.a0 j = 1 := by
      simpa using o (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inr j))
    have haa10 : star (Jd.a1 j) ⬝ᵥ Jd.a0 j = 0 := by
      simpa using o (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr j))
    have haa01 : star (Jd.a0 j) ⬝ᵥ Jd.a1 j = 0 := by
      simpa using o (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inl j))
    have ob := Jd.orthB j
    have hbb11 : star (Jd.b1 j) ⬝ᵥ Jd.b1 j = 1 := by simpa using ob true true
    have hbb00 : star (Jd.b0 j) ⬝ᵥ Jd.b0 j = 1 := by simpa using ob false false
    have hbb10 : star (Jd.b1 j) ⬝ᵥ Jd.b0 j = 0 := by simpa using ob true false
    have hbb01 : star (Jd.b0 j) ⬝ᵥ Jd.b1 j = 0 := by simpa using ob false true
    rw [hb1] at hbb11 hbb10 hbb01
    rw [hb0] at hbb00 hbb10 hbb01
    simp only [star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, haa11, haa00, haa10, haa01, smul_eq_mul, mul_one, mul_zero, add_zero,
      zero_add] at hbb11 hbb00 hbb10 hbb01
    have hX : star (c 0) * c 0 + star (c 2) * c 2 = 1 := by
      linear_combination (c 0 * star (c 2)) * hbb10 - (star (c 1) * c 3) * hbb01 +
        (star (c 3) * c 3) * hbb11 + (1 - star (c 0) * c 0) * hbb00
    have hY : star (c 0) * c 1 + star (c 2) * c 3 = 0 := by
      linear_combination (-(star (c 0) * c 1)) * hbb00 + (star (c 0) * c 3) * hbb01 +
        (star (c 2) * c 1) * hbb10 - (star (c 2) * c 3) * hbb11
    have ha1 : Jd.a1 j = star (c 0) • Jd.b1 j + star (c 2) • Jd.b0 j := by
      rw [hb1, hb0]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (-(Jd.a1 j i)) * hX - (Jd.a0 j i) * hY
    have hip : star (Jd.b1 j) ⬝ᵥ Jd.a1 j = star (c 0) := by
      rw [hb1]
      simp only [star_add, star_smul, add_dotProduct, smul_dotProduct, haa11, haa01, smul_eq_mul,
        mul_one, mul_zero, add_zero]
    rw [hip]
    conv_lhs => rw [ha1]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, (Jd.actB2 j).1, (Jd.actB2 j).2,
      smul_zero, add_zero]
  conv_lhs => rw [hPA]
  rw [Matrix.mul_add, Matrix.add_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_mul, add_comm]
  congr 1
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hconj, hPBa1 j, P2M_b20f56f4.proj_smul]
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    have hp0 : proj (0 : ι → ℂ) = 0 := by simp [proj]
    by_cases ha : Jd.aOne j <;> by_cases hb : Jd.bOne j <;> simp [ha, hb, hconj, Jd.actB1, hp0]


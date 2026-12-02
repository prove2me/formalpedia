-- Prove2me | solution 1 for GlobalTheory.eq_div_smul_one_tmul
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:21:53.548213+00:00
-- url     : https://prove2.me/submissions/4af5b1e8-4589-482b-9891-1d0b661ac4a5

import Definitions.hex_cd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveProdQuotientOfMemAnnihilatorKer

set_option autoImplicit false
noncomputable section
open TensorProduct
open GlobalTheory
variable {R D : Type*} [CommRing R] [CommRing D] [Algebra R D]

theorem solution {K : Type*} [Field K] [Algebra R K] {ε : D →ₐ[R] R} {Λ : D}
    (hΛ : Λ ∈ (RingHom.ker ε).annihilator) (h0 : algebraMap R K (ε Λ) ≠ 0)
    {T : K ⊗[R] D} (hT : T ∈ (RingHom.ker (augmentationBaseChange K ε)).annihilator) :
    T = (augmentationBaseChange K ε T / algebraMap R K (ε Λ)) • (1 : K) ⊗ₜ[R] Λ := by
  have hΛmul (d : D) : d * Λ = algebraMap R D (ε d) * Λ := by
    have hd : d - algebraMap R D (ε d) ∈ RingHom.ker ε := by
      change ε (d - algebraMap R D (ε d)) = 0
      simp
    have hh := Submodule.mem_annihilator.mp hΛ _ hd
    change Λ * (d - algebraMap R D (ε d)) = 0 at hh
    rw [mul_sub, sub_eq_zero] at hh
    exact (mul_comm d Λ).trans (hh.trans (mul_comm Λ _))
  have hmul (x : K ⊗[R] D) :
      x * ((1 : K) ⊗ₜ[R] Λ) = (augmentationBaseChange K ε x) • ((1 : K) ⊗ₜ[R] Λ) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [add_mul, map_add, add_smul, hx, hy]
    | tmul k d =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, augmentationBaseChange_tmul,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one, hΛmul]
      rw [← Algebra.smul_def, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        Algebra.smul_def, mul_comm (algebraMap R K (ε d)) k]
  have hm : ((1 : K) ⊗ₜ[R] Λ) - (algebraMap R K (ε Λ)) • (1 : K ⊗[R] D) ∈
      RingHom.ker (augmentationBaseChange K ε) := by
    change augmentationBaseChange K ε _ = 0
    simp only [map_sub, augmentationBaseChange_tmul, one_mul, map_smul, map_one, smul_eq_mul, mul_one, sub_self]
  have ht := Submodule.mem_annihilator.mp hT _ hm
  change T * (((1 : K) ⊗ₜ[R] Λ) - (algebraMap R K (ε Λ)) • (1 : K ⊗[R] D)) = 0 at ht
  rw [mul_sub, mul_smul_comm, mul_one, sub_eq_zero, hmul] at ht
  have hs := congrArg (fun x : K ⊗[R] D => (algebraMap R K (ε Λ))⁻¹ • x) ht
  simpa only [smul_smul, inv_mul_cancel₀ h0, one_smul, div_eq_mul_inv, mul_comm] using hs.symm

#check solution
#print axioms solution

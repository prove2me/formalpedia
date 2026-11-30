-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.LatTest.eigProj_reg_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:41:23.861055+00:00
-- url     : https://prove2.me/submissions/94929415-a744-4ff7-b8d7-0a0c811b496c

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_1e.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsDiffGenerator
import Definitions.hex_79.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigSubEqDifferentSmulEigQuot
import Definitions.hex_ac.hex_71.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_EigProjRegNeZero
import Theorems.hex_08.hex_85.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatTest_sum_dualInt_mul
import Theorems.hex_cc.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatTest_regAct_basis
import Theorems.hex_8c.hex_4a.Thm_GlobalTheory_CompanionTheory_Ar_HT_ProjEig_sum_dualInt_mul
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.LatTest
open Module NumberField TensorProduct
variable {A : Type} [CommRing A] {K : Type} [Field K] [Algebra A K]
  {V : Type} [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower A K V]
  {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.CompanionTheory.Ar.HT.LatTest
theorem _root_.solution (σ : E →+* K) : eigProj (regAct K E) σ 1 ≠ 0 := by
  intro h
  let φ : K ⊗[ℤ] 𝓞 E →ₐ[K] K := Algebra.TensorProduct.lift (AlgHom.id K K)
    (σ.comp (algebraMap (𝓞 E) E)).toIntAlgHom (fun _ _ => Commute.all _ _)
  have h1 := congrArg φ h
  simp only [eigProj, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, regAct_basis,
    Algebra.TensorProduct.basis_apply, map_zero] at h1
  have h2 : ∑ k, σ (dualInt E k * integralBasis E k) = 0 := by
    simpa [φ] using h1
  rw [← map_sum, sum_dualInt_mul, map_one] at h2
  exact one_ne_zero h2
end GlobalTheory.CompanionTheory.Ar.HT.LatTest

-- Prove2me | solution 1 for GlobalTheory.smul_dualContraction_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:10:14.214501+00:00
-- url     : https://prove2.me/submissions/fd0d2d6f-4cba-43eb-a348-7c494160a2d7

import Mathlib
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftCoactionIffIsCoactionComm
import Definitions.hex_49.hex_78.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PredMulSumPadicValNatFactorialAddCardLe
import Definitions.hex_cd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveProdQuotientOfMemAnnihilatorKer
import Theorems.hex_19.hex_1c.Thm_GlobalTheory_smul_eq_smul_of_mem_annihilator_ker
import Theorems.hex_43.hex_53.Thm_GlobalTheory_dualContraction_baseChange
import Theorems.hex_79.hex_e1.Thm_GlobalTheory_baseChange_one_tmul_mem_annihilator_ker
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_7b.hex_50.Thm_GlobalTheory_mem_coactionWeightSpace
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mem_coactionWeightSpace
attribute [local simp] GlobalTheory.pderivEval_X



set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv
open GlobalTheory
open CartierDual
variable {R K H M M' : Type*} [CommRing R] [CommRing K] [Algebra R K] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] [Module K M'] [IsScalarTower R K M']
variable [Semiring H] [Bialgebra R H] [Module.Finite R H] [Module.Projective R H] [IsCocomm R H]
namespace GlobalTheory
theorem _root_.solution {ρ : M →ₗ[R] M ⊗[R] H}
    {ρ' : M' →ₗ[K] M' ⊗[K] (K ⊗[R] H)} {j : M →ₗ[R] M'}
    (hj : ∀ m, AlgebraTensorModule.cancelBaseChange R K K M' H (ρ' (j m)) = j.rTensor H (ρ m))
    {Λ : CartierDual R H} (hΛ : Λ ∈ (RingHom.ker (counitAlgHom R (CartierDual R H))).annihilator)
    {T : CartierDual K (K ⊗[R] H)}
    (hT : T ∈ (RingHom.ker (counitAlgHom K (CartierDual K (K ⊗[R] H)))).annihilator) (m : M) :
    Λ 1 • dualContraction ρ' T (j m) = T 1 • j (dualContraction ρ Λ m) := by
  have h1 : baseChangeLinear R K H (1 ⊗ₜ Λ) 1 = algebraMap R K (Λ 1) := by
    rw [Algebra.TensorProduct.one_def, baseChangeLinear_tmul_tmul]
    simp [Algebra.smul_def]
  have h : algebraMap R K (Λ 1) • T = T 1 • baseChangeLinear R K H (1 ⊗ₜ Λ) :=
    h1 ▸ smul_eq_smul_of_mem_annihilator_ker (R := K) (D := CartierDual K (K ⊗[R] H))
      (ε := counitAlgHom K (CartierDual K (K ⊗[R] H)))
      (baseChange_one_tmul_mem_annihilator_ker (K := K) hΛ) hT
  have h2 := congrArg (fun w => dualContraction ρ' w (j m)) h
  simp only [map_smul, LinearMap.smul_apply, dualContraction_baseChange hj] at h2
  rwa [algebraMap_smul] at h2
end GlobalTheory

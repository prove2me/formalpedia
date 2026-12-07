-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PhiInfIso.phiInf_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:14:00.689224+00:00
-- url     : https://prove2.me/submissions/ea227afa-8cb7-41b1-8649-7cdecaf3be20

import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_f7.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasTemperateGrowthConjPow
import Theorems.hex_9a.hex_b7.Thm_GlobalTheory_CompanionTheory_PhiInfIso_gauss2_apply
import Theorems.hex_b8.hex_94.Thm_GlobalTheory_CompanionTheory_PhiInfIso_hasTemperateGrowth_conj_pow
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_CompanionTheory_PhiInfIso_hasTemperateGrowth_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th ComplexConjugate
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PhiInfIso
namespace GlobalTheory.CompanionTheory.PhiInfIso
theorem _root_.solution (n : ℤ) : PhiInf n ∈ SchC := by
  by_cases hn : 0 ≤ n
  · refine ⟨SchwartzMap.smulLeftCLM ℂ (fun z : ℂ => conj z ^ n.natAbs) gauss2, ?_⟩
    funext z
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_conj_pow _), gauss2_apply,
      smul_eq_mul, PhiInf, if_pos hn]
  · refine ⟨SchwartzMap.smulLeftCLM ℂ (fun z : ℂ => z ^ n.natAbs) gauss2, ?_⟩
    funext z
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_pow _), gauss2_apply,
      smul_eq_mul, PhiInf, if_neg hn]
end GlobalTheory.CompanionTheory.PhiInfIso

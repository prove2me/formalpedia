-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AdelicIntegral.exists_finset_finAt_mem_integralGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:24:09.815702+00:00
-- url     : https://prove2.me/submissions/929742a1-4c7a-4f13-82cb-f631cca1e830

import Mathlib
import Definitions.hex_16.hex_d7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_TTRANS
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_01.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinsetFinAtMemIntegralGL
import Theorems.hex_3d.hex_fa.Thm_GroundTheory_Automorphic_Reduction_exists_finite_forall_mem_integralGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdelicIntegral
namespace GlobalTheory.CompanionTheory.AdelicIntegral
theorem _root_.solution :
    ∀ h : Ad3.R.G2, ∃ S : Finset Ad3.Pl, ∀ v ∉ S,
      GroundTheory.Automorphic.Reduction.finAt v h ∈ GroundTheory.Automorphic.GLnLocal.integralGL (Ad3.Qv v) 2 := by
  intro h
  obtain ⟨S, hS⟩ := GroundTheory.Automorphic.Reduction.exists_finite_forall_mem_integralGL
    (isCompact_singleton (x := h))
  exact ⟨S, fun v hv => hS h rfl v hv⟩
end GlobalTheory.CompanionTheory.AdelicIntegral

-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SmallSec.sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:49:56.316485+00:00
-- url     : https://prove2.me/submissions/ecea5656-3597-4fcd-9127-22f3e98624ce

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_95.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetThreePointsEqExpansion
import Definitions.hex_eb.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerAdditiveCharacterEquivariance
import Definitions.hex_72.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSmoothness
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefined
import Definitions.hex_82.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecSet
import Definitions.hex_27.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsTrivialOnPrincipal
import Definitions.hex_7a.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusEqOneOfSubOneMemValBallPos
import Definitions.hex_20.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IndicatorIsLocallyConstant
import Definitions.hex_0a.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneSubInvMemIff
import Definitions.hex_ba.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VolumesNeZero
import Definitions.hex_57.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLocallyConstantOfIsStd
import Definitions.hex_f6.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PFTSecFunOfNotMem
import Definitions.hex_c5.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusOfSubOne
import Definitions.hex_b8.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemCongruenceSubgroupOfEntries
import Definitions.hex_4b.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsWhittakerSupportedNearOne
import Theorems.hex_05.hex_6b.Thm_GlobalTheory_CompanionTheory_KTwoWhittakerSubgroup_main
import Theorems.hex_47.hex_60.Thm_GlobalTheory_CompanionTheory_LocalTestVectors_main
import Theorems.hex_be.hex_ad.Thm_GlobalTheory_CompanionTheory_SintSec_main
import Theorems.hex_67.hex_07.Thm_GlobalTheory_CompanionTheory_SmallSec_pFT_secFun
import Theorems.hex_c3.hex_c1.Thm_GlobalTheory_CompanionTheory_SmallSec_secFun_mem_SB_of_isStd
import Theorems.hex_10.hex_7a.Thm_GlobalTheory_CompanionTheory_VolNe_volumes_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.SmallSec
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmallSec
namespace GlobalTheory.CompanionTheory.SmallSec
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F Circle), IsStd ψ → ∀ (W' : GL (Fin 2) F → ℂ) (m : ℕ), 1 ≤ m →
  (∀ g, ∀ u ∈ GLnLocal.congruenceSubgroup F 2 m, W' (g * u) = W' g) →
  ∃ Φ ∈ LFS.SB F, ∃ c : ℂ, c ≠ 0 ∧
    (∀ h : GL (Fin 2) F, h.val 1 0 ∈ valBall F (m : ℤ) → h.val 1 1 - 1 ∈ valBall F (m : ℤ) →
      LFS.Wp ψ W' Φ (GL2LocalData.em h) = c * mp (Matrix.GeneralLinearGroup.det h) (1 / 2) * W' h) ∧
    (∀ h : GL (Fin 2) F, ¬ (h.val 1 0 ∈ valBall F (m : ℤ) ∧ h.val 1 1 - 1 ∈ valBall F (m : ℤ)) →
      LFS.Wp ψ W' Φ (GL2LocalData.em h) = 0) := by
  intro F _ _ _ _ _ _ ψ hψ W' m hm hW'
  obtain ⟨hV, -, hK⟩ := GlobalTheory.CompanionTheory.VolNe.volumes_ne_zero F ψ
  obtain ⟨h1, h0⟩ := GlobalTheory.CompanionTheory.SintSec.main F ψ hψ W' m hm hW' (secFun ψ m) (GlobalTheory.CompanionTheory.SmallSec.secFun_mem_SB_of_isStd F ψ hψ m) _
    (fun A ξ h => (GlobalTheory.CompanionTheory.SmallSec.pFT_secFun F ψ hψ m A ξ).1 h) (fun A ξ h => (GlobalTheory.CompanionTheory.SmallSec.pFT_secFun F ψ hψ m A ξ).2 h)
  exact ⟨secFun ψ m, GlobalTheory.CompanionTheory.SmallSec.secFun_mem_SB_of_isStd F ψ hψ m, _, mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.2 (hV _)))
    (Complex.ofReal_ne_zero.2 (hK m)), h1, h0⟩
end GlobalTheory.CompanionTheory.SmallSec

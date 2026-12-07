-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TorSB.tor_schwartzBruhat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:09:41.512209+00:00
-- url     : https://prove2.me/submissions/852f029f-f81c-42fb-b474-94742d55638f

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_95.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetThreePointsEqExpansion
import Definitions.hex_eb.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerAdditiveCharacterEquivariance
import Definitions.hex_72.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSmoothness
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefined
import Definitions.hex_82.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecSet
import Definitions.hex_20.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IndicatorIsLocallyConstant
import Theorems.hex_2a.hex_2b.Thm_GlobalTheory_CompanionTheory_TorSB_torF_mem
import Theorems.hex_be.hex_8b.Thm_GlobalTheory_CompanionTheory_TorSB_torG_mem
import Theorems.hex_fd.hex_20.Thm_GlobalTheory_CompanionTheory_TorSB_pt_mem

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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorSB
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.TorSB
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F Circle), IsStd ψ → ∀ n : ℕ, 1 ≤ n →
  torF F n ∈ schwartzBruhat F ∧ torG ψ n ∈ schwartzBruhat F ∧ Ad3.SchwartzSpaceL2.pt (torF F n) (torG ψ n) ∈ GodementSectionLocal.schwartzBruhat2 F := by
  intro F _ _ _ _ _ _ ψ hψ n _
  exact ⟨torF_mem n, torG_mem hψ n, pt_mem (torF_mem n) (torG_mem hψ n)⟩
end GlobalTheory.CompanionTheory.TorSB

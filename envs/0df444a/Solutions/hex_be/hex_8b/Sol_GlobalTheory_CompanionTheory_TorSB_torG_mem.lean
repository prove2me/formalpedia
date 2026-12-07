-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TorSB.torG_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:14:23.505265+00:00
-- url     : https://prove2.me/submissions/9a0fe77b-9ad8-4c5f-af0d-9936bb1dbeff

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_95.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetThreePointsEqExpansion
import Definitions.hex_eb.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerAdditiveCharacterEquivariance
import Definitions.hex_72.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSmoothness
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefined
import Definitions.hex_82.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecSet
import Definitions.hex_20.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IndicatorIsLocallyConstant
import Theorems.hex_b1.hex_dd.Thm_GlobalTheory_CompanionTheory_TorSB_psi_isLocallyConstant
import Theorems.hex_41.hex_01.Thm_GlobalTheory_CompanionTheory_TorSB_indicator_isLocallyConstant
import Theorems.hex_73.hex_dd.Thm_GroundTheory_LocalField_isClosed_valBall
import Theorems.hex_01.hex_30.Thm_GroundTheory_LocalField_isOpen_valBall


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
theorem _root_.solution {ψ : AddChar F Circle} (hψ : IsStd ψ) (n : ℕ) : torG ψ n ∈ schwartzBruhat F := by
  have hcl : IsClopen (valBall F (-(n : ℤ)) : Set F) :=
    ⟨isClosed_valBall _, isOpen_valBall _⟩
  refine ⟨indicator_isLocallyConstant hcl (psi_isLocallyConstant hψ), ?_⟩
  exact HasCompactSupport.intro (isCompact_valBall (-(n : ℤ)))
    fun x hx => Set.indicator_of_notMem hx _
end GlobalTheory.CompanionTheory.TorSB

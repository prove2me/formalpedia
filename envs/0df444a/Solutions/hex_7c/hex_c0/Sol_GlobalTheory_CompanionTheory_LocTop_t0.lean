-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocTop.t0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:57:23.307418+00:00
-- url     : https://prove2.me/submissions/bf952f50-a29b-49d8-a6aa-2658925a9bc8

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_44.hex_95.Def_GroundTheory_LocalFields_Uniqueness
import Definitions.hex_db.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapTorusSurjective
import Theorems.hex_d1.hex_2a.Thm_GlobalTheory_CompanionTheory_LocTop_isOpen_unitGL
import Theorems.hex_06.hex_ef.Thm_GlobalTheory_CompanionTheory_LocTop_isCompact_unitGL
import Theorems.hex_43.hex_8e.Thm_GlobalTheory_CompanionTheory_LocTop_locallyCompact_GL
import Theorems.hex_79.hex_98.Thm_GlobalTheory_CompanionTheory_LocTop_secondCountable_GL
import Theorems.hex_60.hex_8e.Thm_GlobalTheory_CompanionTheory_LocTop_isClosed_twCent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Tf.Loc GroundTheory.LocalField Topology
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocTop
namespace GlobalTheory.CompanionTheory.LocTop
theorem _root_.solution : T0 := by
  refine ⟨fun F _ _ _ _ n => ?_, ?_⟩
  · haveI : T2Space F := t2Space_of_isNonarchimedeanLocalField F
    exact ⟨locallyCompact_GL F n, secondCountable_GL F n, isOpen_unitGL F n, isCompact_unitGL F n⟩
  · intro k E _ _ _ _ _ _ _ _ _ _ _ _ _ σ _ n δ
    haveI : T2Space E := t2Space_of_isNonarchimedeanLocalField E
    exact isClosed_twCent σ (continuous_algHom σ.toAlgHom) n δ
end GlobalTheory.CompanionTheory.LocTop

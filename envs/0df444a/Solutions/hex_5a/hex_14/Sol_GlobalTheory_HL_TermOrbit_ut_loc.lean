-- Prove2me | solution 1 for GlobalTheory.HL.TermOrbit.ut_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:38:02.939301+00:00
-- url     : https://prove2.me/submissions/df8740c5-590e-49dc-bfb7-d15b622af538

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_48.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TermDefPf
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_15.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeDatumEquivariantFlagIsometriesStatement
import Definitions.hex_f0.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermsOrbitsHeightsAmplitudesInCoordinatesStatement
import Definitions.hex_ce.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryExtendsLocalIsometryStatement
import Definitions.hex_f3.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramesStabilizerActsOnTerms
import Definitions.hex_40.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanToZero
import Definitions.hex_ca.hex_dd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AutLzFiniteOfLoop
import Definitions.hex_3e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalDatumOfTermInMovedLatticeOrbit
import Theorems.hex_60.hex_c8.Thm_Formalism_L2_SG_Pf_BBTie_bt_frFac_unit
import Theorems.hex_cd.hex_f8.Thm_GlobalTheory_HL_FrameStabLat_span_le
import Theorems.hex_03.hex_93.Thm_GlobalTheory_LocExt_baseChange_mem_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.HL GlobalTheory.LocOver
open scoped Pointwise ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.TermOrbit
open Formalism.L2.SG.Pf
variable {D : D7}
namespace GlobalTheory.HL.TermOrbit
theorem _root_.solution (Z : LocDat D) (p : PlF D) {γ : (VS D).V ≃ₗ[D.host.E] (VS D).V}
    {g : Vp D p ≃ₗ[(D.s.atP p).Ep] Vp D p} (hext : Ext p γ g) {f f' : Fin (D.R.rS + 1) → (VS D).V}
    (h : UT D.host.E γ f f') :
    UT (D.s.atP p).Ep g (fun a => frFac Z.δ p a • baseChange₂ D p (f a)) (fun a => frFac Z.δ p a • baseChange₂ D p (f' a)) := by
  intro b
  have e1 : g (frFac Z.δ p b • baseChange₂ D p (f b)) - frFac Z.δ p b • baseChange₂ D p (f' b) =
      frFac Z.δ p b • baseChange₂ D p (γ (f b) - f' b) := by
    rw [map_smul, hext, map_sub, smul_sub]
  rw [e1]
  refine Submodule.smul_mem _ _ ?_
  have h2 := GlobalTheory.LocExt.baseChange_mem_span p (h b)
  refine Submodule.span_le.2 ?_ h2
  rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  obtain ⟨u, hu⟩ := Formalism.L2.SG.Pf.BBTie.bt_frFac_unit Z p a
  have e2 : baseChange₂ D p (f' a) = ((u⁻¹ : (D.s.atP p).Epˣ) : (D.s.atP p).Ep) • (frFac Z.δ p a • baseChange₂ D p (f' a)) := by
    rw [← hu, smul_smul, Units.inv_mul, one_smul]
  rw [e2]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)
end GlobalTheory.HL.TermOrbit

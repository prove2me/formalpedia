-- Prove2me | solution 1 for GlobalTheory.PlaceComponent.wAt_actO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:54:10.903112+00:00
-- url     : https://prove2.me/submissions/e0e93741-7cc6-48c4-8527-0e158a4bc36d

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_29.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicUnitaryComponentAtPlaceLaws
import Theorems.hex_b9.hex_81.Thm_GlobalTheory_PlaceComponent_mix_act_smul
import Theorems.hex_0f.hex_37.Thm_GlobalTheory_PlaceComponent_idem_mul_self
import Theorems.hex_27.hex_b6.Thm_GlobalTheory_PlaceComponent_actO_gAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PlaceComponent
variable {D : D7}
namespace GlobalTheory.PlaceComponent
theorem _root_.solution (S T : HSp D) (p : Place D) (g : GA D S) (h : GA D T) (w : WO S T) :
    wAt p (actO S T g h w) = actO S T (gAt S p g) (gAt T p h) (wAt p w) := by
  rw [actO_gAt]
  exact mix_act_smul (idem_mul_self p) _ _ _
end GlobalTheory.PlaceComponent

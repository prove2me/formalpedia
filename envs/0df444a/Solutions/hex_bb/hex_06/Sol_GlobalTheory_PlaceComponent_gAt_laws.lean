-- Prove2me | solution 1 for GlobalTheory.PlaceComponent.gAt_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:06:46.727291+00:00
-- url     : https://prove2.me/submissions/b4d607dd-c790-48ea-88da-0f99fc46fa81

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_29.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicUnitaryComponentAtPlaceLaws
import Theorems.hex_7a.hex_ed.Thm_GlobalTheory_PlaceComponent_mt_gAt
import Theorems.hex_1b.hex_63.Thm_GlobalTheory_PlaceComponent_gAt_gAt_self
import Theorems.hex_78.hex_22.Thm_GlobalTheory_PlaceComponent_gAt_gAt_ne
import Theorems.hex_27.hex_b6.Thm_GlobalTheory_PlaceComponent_actO_gAt
import Theorems.hex_70.hex_96.Thm_GlobalTheory_PlaceComponent_wAt_actO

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
theorem _root_.solution : ∀ (D : D7), (∀ (V : HSp D) (p : Place D) (g : GA D V), Formalism.L2.Theta.mt V (gAt V p g) = idem D p • Formalism.L2.Theta.mt V g + (1 - idem D p) • (1 : Matrix (Fin V.rank) (Fin V.rank) (AE D)) ∧ gAt V p (gAt V p g) = gAt V p g ∧ ∀ q, q ≠ p → gAt V q (gAt V p g) = 1) ∧ ∀ (S T : HSp D) (p : Place D) (g : GA D S) (h : GA D T) (w : WO S T), actO S T (gAt S p g) (gAt T p h) w = idem D p • actO S T g h w + (1 - idem D p) • w ∧ wAt p (actO S T g h w) = actO S T (gAt S p g) (gAt T p h) (wAt p w) :=
  fun _ => ⟨fun V p g => ⟨mt_gAt V p g, gAt_gAt_self V p g, gAt_gAt_ne V p g⟩,
    fun S T p g h w => ⟨actO_gAt S T p g h w, wAt_actO S T p g h w⟩⟩
end GlobalTheory.PlaceComponent

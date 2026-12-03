-- Prove2me | solution 1 for Formalism.L2.SG.Pf.piU_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:16:50.333345+00:00
-- url     : https://prove2.me/submissions/fba4ba69-c07d-4dc8-9c8f-d4434d9f25c8

import Mathlib
import Definitions.hex_67.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_IUnfold
import Definitions.hex_fb.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HaarOn
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Topology Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf
theorem _root_.solution (g : Hinf X u) (ξ : X.Vpi u) : ‖piRep X u g ξ‖ = ‖ξ‖ := by
  have hg := hinf_le_sinf X u _ g.2
  exact ((X.piU u (g : X.B.I.Ginf)).toLinearMap.isometryOfInner
    (fun x y => (X.piU_rep u).2.2.1 _ hg x y)).norm_map ξ
end Formalism.L2.SG.Pf

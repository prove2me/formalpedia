-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.oneSec_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:25:30.486849+00:00
-- url     : https://prove2.me/submissions/cde69971-ea9b-48f9-bdec-17c6e6d0c66f

import Mathlib
import Definitions.hex_30.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_KProps
import Definitions.hex_d1.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ResMIncl
import Definitions.hex_d3.hex_ef.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_SplitField
import Definitions.hex_fc.hex_2e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_gr_aff
import Definitions.hex_52.hex_68.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_TfBaseField
import Theorems.hex_9b.hex_35.Thm_GlobalTheory_CompanionTheory_AlmostFinite_BS_ext
import Theorems.hex_1a.hex_f0.Thm_GlobalTheory_CompanionTheory_GrForm_gr_aff
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
universe w v u
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb CH CrystallineSemistableComparison.Auxff
variable {K : Type} [CommRing K] {X Y Z : Scheme.{0}}
namespace CrystallineSemistableComparison.HT
theorem _root_.solution (q : X ⟶ Spec (CommRingCat.of K)) {T T' : Thick (smFun X q)} (φ : T ⟶ T') :
    ((grT (smFun X q) 0).map φ).hom (oneSec q T) = oneSec q T' :=
  Subtype.ext (congrArg (Ideal.Quotient.mk _) (map_one φ.φ))
end CrystallineSemistableComparison.HT

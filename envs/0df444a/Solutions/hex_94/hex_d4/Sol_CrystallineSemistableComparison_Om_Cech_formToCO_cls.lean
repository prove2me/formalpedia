-- Prove2me | solution 1 for CrystallineSemistableComparison.Om.Cech.formToCO_cls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:49:47.585862+00:00
-- url     : https://prove2.me/submissions/bf471036-74df-4bb0-96cc-d0f59c9c1ab7

import Mathlib
import Definitions.hex_5d.hex_26.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_PullCochMemCoboundaries
import Definitions.hex_68.hex_43.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_GlobalDifferentialForms_FormCos
import Definitions.hex_be.hex_03.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_Bridge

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
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open CrystallineSemistableComparison CrystallineSemistableComparison.Om CrystallineSemistableComparison.Om.Cech
open GroundTheory.Arith.SchemeCoh
variable {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) {ι : Type} (U : ι → X.Opens) (a : ℕ)
namespace CrystallineSemistableComparison.Om.Cech
theorem _root_.solution {n : ℕ} (c : (Glob.formCos q U a).X n) (hc : (Glob.formCos q U a).cx.d n c = 0) :
    formToCO q U a n ((Glob.formCos q U a).cx.cls c hc) =
      cls (formCoch q U a n c) (by rw [← formCoch_d]; exact (congrArg _ hc).trans (map_zero _)) := rfl
end CrystallineSemistableComparison.Om.Cech

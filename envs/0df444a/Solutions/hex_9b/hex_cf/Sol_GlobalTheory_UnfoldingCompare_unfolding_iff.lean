-- Prove2me | solution 1 for GlobalTheory.UnfoldingCompare.unfolding_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:12:54.230449+00:00
-- url     : https://prove2.me/submissions/8803f3b3-b45a-4eb6-980a-adb9aad9f62e

import Mathlib
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_34.hex_21.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeTensorUnfolding
import Definitions.hex_b2.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InfiniteCoordinateUnfold
import Definitions.hex_7a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FundamentalDomainNeZero
import Theorems.hex_5c.hex_9a.Thm_GlobalTheory_UnfoldingCompare_setting_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnfoldingCompare
open NumberField MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open scoped ENNReal TensorProduct
namespace GlobalTheory.UnfoldingCompare
theorem _root_.solution (D : D7) : IndefiniteRowSideFullHecke.InfiniteCoordinateUnfold.Unfolding D ↔ IndefiniteRowSideFullHecke.LatticeTensorUnfolding.Unfolding D :=
  letI := D.host.cmStar
  setting_iff D fun W W' ι => ∀ y : W'.V, y ∈ W'.L0 ↔ ι y ∈ W.L0
end GlobalTheory.UnfoldingCompare

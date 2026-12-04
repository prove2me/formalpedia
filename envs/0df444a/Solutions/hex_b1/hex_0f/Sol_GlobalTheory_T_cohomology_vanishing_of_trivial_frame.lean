-- Prove2me | solution 1 for GlobalTheory.T.cohomology_vanishing_of_trivial_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T18:33:01.622611+00:00
-- url     : https://prove2.me/submissions/2973db71-7913-4a65-b15f-0c1180231d60

import Mathlib
import Definitions.hex_51.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CohomologyVanishingOfTrivialFrame
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_48.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CohomologyVanishingOfTrivialFrameStatement
import Theorems.hex_bd.hex_9b.Thm_GlobalTheory_CompanionTheory_FramedSite_cohomology_subsingleton_of_frame_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C} (E : Frame Φ 0) (F : C ⥤ ModuleCat.{0} R),
    Subsingleton (F.obj E.D) → ∀ n, Subsingleton (CH.H F n) := by
  first | exact @GlobalTheory.CompanionTheory.FramedSite.cohomology_subsingleton_of_frame_zero | exact GlobalTheory.CompanionTheory.FramedSite.cohomology_subsingleton_of_frame_zero | (intros; apply GlobalTheory.CompanionTheory.FramedSite.cohomology_subsingleton_of_frame_zero <;> assumption)
end _root_.GlobalTheory.T

-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Diso.isPdm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:32:48.741663+00:00
-- url     : https://prove2.me/submissions/3b183941-2a3f-4331-b8b3-2d2a09d7fdd9

import Mathlib
import Definitions.hex_22.hex_f0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_ExistsDpPow
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_10.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GradedChartDegrees_GDSpec
import Theorems.hex_f1.hex_c9.Thm_CrystallineSemistableComparison_exists_pd_l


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
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Diso
variable (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O]
variable {l O}
namespace CrystallineSemistableComparison.Pb.Diso
theorem _root_.solution (h : OL l O) (m : ℕ) : R.IsPd (Ideal.Quotient.mk _) (Ideal.span {(l : O)}) (pdm h m) :=
  (exists_pd_l l h.unit h.tf m).choose_spec
end CrystallineSemistableComparison.Pb.Diso

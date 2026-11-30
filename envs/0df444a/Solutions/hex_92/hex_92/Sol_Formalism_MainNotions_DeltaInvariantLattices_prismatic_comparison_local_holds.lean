-- Prove2me | solution 1 for Formalism.MainNotions.DeltaInvariantLattices.prismatic_comparison_local_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T10:08:40.312052+00:00
-- url     : https://prove2.me/submissions/fd04e08a-d5fb-46da-91c6-ade250118046

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Theorems.hex_bc.hex_21.Thm_Formalism_MainNotions_DeltaInvariantLattices_prismatic_comparison_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DeltaInvariantLattices
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations PowerSeries Module TensorProduct
variable (LT : LocTheory) (AI : ∀ (l : ℕ) [Fact l.Prime], LocAinf l (LT l))
  (HW : HWOf LT) (Et : FonOf LT AI HW)
namespace Formalism.MainNotions.DeltaInvariantLattices
theorem _root_.solution : PrismaticComparisonLocal LT AI HW Et := fun l _ K s LL h => prismatic_comparison_holds _ _
end Formalism.MainNotions.DeltaInvariantLattices

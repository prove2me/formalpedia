-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.definite_volume_mass_of_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:31:41.225814+00:00
-- url     : https://prove2.me/submissions/11372099-634d-4b30-b977-e2167547362b

import Definitions.hex_08.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_MassRatioUnfoldedOfTheoremTwo
import Definitions.hex_9c.hex_47.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeUnderScaleOfGeneral
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Definitions.hex_dd.hex_83.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_MassUpperBoundClosed
import Definitions.hex_62.hex_53.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TheoremThreeHypothesesOfMultiplicity
import Definitions.hex_be.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_DiscreteSeriesOfFormalDegree
import Theorems.hex_52.hex_aa.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_volume_mass_ge_two
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable [Fact Formalism.HermitianLattices.Ext.L3.HermRepUnram]
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
theorem _root_.solution (D : D7) (h2 : Conclusion2 D) (h0 : volumeAtLevelZero D 0) (h1 : volumeAtLevelZero D 1) (h2' : volumeAtLevelZero D 2) :
    DefiniteVolumeEqMass D := by
  intro W hW hsig
  rcases (show W.rank = 0 ∨ W.rank = 1 ∨ 2 ≤ W.rank by omega) with e | e | e
  · rw [e]; exact h0 W hW hsig e
  · rw [e]; exact h1 W hW hsig e
  · exact volume_mass_ge_two D h2 h2' _ e W hW hsig rfl
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes

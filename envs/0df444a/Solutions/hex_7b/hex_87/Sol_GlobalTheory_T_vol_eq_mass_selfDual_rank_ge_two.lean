-- Prove2me | solution 1 for GlobalTheory.T.vol_eq_mass_selfDual_rank_ge_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:43:45.27251+00:00
-- url     : https://prove2.me/submissions/42f0b326-e61a-4c54-a560-78be6e6e72e4

import Mathlib
import Definitions.hex_f5.hex_db.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_VolEqMassSelfDualRankGeTwo
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Definitions.hex_76.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_VolEqMassSelfDualRankGeTwoStatement
import Theorems.hex_33.hex_b6.Thm_GlobalTheory_Glob_vol_eq_massI_of_two_le_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D : D7, VolTie D → Conclusion2 D → DefiniteVolumeEqMass D → ∀ (W : HSpace D.host.E) (P Q : ℕ), W.SigOK → (∀ τ, W.sig τ = (P, Q)) → 2 ≤ P + Q → D.vol W = massI D (P + Q) := by
  first | exact @GlobalTheory.Glob.vol_eq_massI_of_two_le_rank | exact GlobalTheory.Glob.vol_eq_massI_of_two_le_rank | (intros; apply GlobalTheory.Glob.vol_eq_massI_of_two_le_rank <;> assumption)
end _root_.GlobalTheory.T

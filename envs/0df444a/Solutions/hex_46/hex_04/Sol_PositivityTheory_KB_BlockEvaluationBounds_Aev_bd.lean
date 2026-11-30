-- Prove2me | solution 1 for PositivityTheory.KB.BlockEvaluationBounds.Aev_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:10:24.067141+00:00
-- url     : https://prove2.me/submissions/f566bcbc-3d8a-4854-8ae6-93088f75832f

import Definitions.hex_e5.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_SinvOfSwt
import Definitions.hex_8b.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_OddWeightCycles_WOneOdd
import Definitions.hex_56.hex_ad.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBStarOdd
import Definitions.hex_10.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_OddWeightCycles_AevApply
import Theorems.hex_4a.hex_04.Thm_PositivityTheory_KB_BlockEvaluationBounds_Aev_apply
import Theorems.hex_41.hex_8e.Thm_PositivityTheory_KB_BlockInvariants_fInv_ext
import Theorems.hex_f5.hex_1d.Thm_PositivityTheory_KB_BlockInvariants_intP_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockEvaluationBounds
open BlockInvariants
variable {L : Type} [Field L] [NumberField L]
namespace PositivityTheory.KB.BlockEvaluationBounds
theorem _root_.solution (hE : SEv) (hS : SStokes) (hG : AGood) (hWI : WInv) {m k : ℕ} (x : Pat L (k + 1))
    (z : Chn (Gm L m) (k + 1)) (hz : IsBd z) : Aev m x z = 0 := by
  have hI : ∀ g, FInv (ext (AT (N := m) x)) g := fInv_ext (hWI L m _ x)
  rw [Aev_apply]
  exact (hE (Gm L m) (Gp L m) (Pos L m) (emb L m) k _ (fun g y => intP_inv hI (emb L m g) y)
    (hG hS L m _ _ hI).2).1 _ z hz
end PositivityTheory.KB.BlockEvaluationBounds

-- Prove2me | solution 1 for PositivityTheory.KB.BlockEvaluationBounds.Aev_blk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:10:17.321775+00:00
-- url     : https://prove2.me/submissions/9fc10942-d373-43cf-80f9-a379dc064c2c

import Definitions.hex_e5.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_SinvOfSwt
import Definitions.hex_8b.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_OddWeightCycles_WOneOdd
import Definitions.hex_56.hex_ad.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBStarOdd
import Definitions.hex_10.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_OddWeightCycles_AevApply
import Theorems.hex_4a.hex_04.Thm_PositivityTheory_KB_BlockEvaluationBounds_Aev_apply
import Theorems.hex_e7.hex_96.Thm_PositivityTheory_KB_BlockInvariants_blkL_one
import Theorems.hex_db.hex_52.Thm_PositivityTheory_KB_BlockInvariants_ev_blk
import Theorems.hex_98.hex_68.Thm_PositivityTheory_KB_BlockInvariants_ev_mul
import Theorems.hex_cc.hex_71.Thm_PositivityTheory_KB_BlockInvariants_ext_one
import Theorems.hex_33.hex_1e.Thm_PositivityTheory_KB_BlockInvariants_ext_smul
import Theorems.hex_ed.hex_d3.Thm_PositivityTheory_KB_BlockInvariants_ext_uniq
import Theorems.hex_41.hex_8e.Thm_PositivityTheory_KB_BlockInvariants_fInv_ext
import Theorems.hex_7c.hex_85.Thm_PositivityTheory_KB_BlockInvariants_intP_congr
import Theorems.hex_b0.hex_6e.Thm_PositivityTheory_KB_BlockInvariants_intP_smul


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
theorem _root_.solution (hWB : WBlk) (hWI : WInv) (hTB : TBlk) (hPB : PBlk) (d n : ℕ) {q : ℕ} (x : Pat L q)
    (z : Chn (Gm L n) q) : Aev (d * n) x (cmap (psi (𝓞 L) d n) q z) = (d : ℝ) ^ ncyc x.1 * Aev n x z := by
  rw [Aev_apply, Aev_apply, ev_blk hTB, ← ev_mul]
  congr 1
  rw [← intP_smul]
  refine intP_congr fun p hp => ?_
  rw [ext_uniq (hPB L d n _ _ (fInv_ext (hWI L (d * n) _ x))) hp]
  simp only [pullF, add_zero]
  rw [blkL_one, ext_one (hWI L (d * n) _ x), hWB L d n _ x, ext_smul]
end PositivityTheory.KB.BlockEvaluationBounds

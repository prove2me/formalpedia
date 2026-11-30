-- Prove2me | solution 1 for PositivityTheory.KB.BlockEvaluationBounds.Aev_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:13:57.595664+00:00
-- url     : https://prove2.me/submissions/b3a988cf-73c6-4154-9f22-afd96e3ef41f

import Definitions.hex_e5.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_SinvOfSwt
import Definitions.hex_8b.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_OddWeightCycles_WOneOdd
import Definitions.hex_56.hex_ad.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBStarOdd
import Definitions.hex_10.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_OddWeightCycles_AevApply
import Theorems.hex_4a.hex_04.Thm_PositivityTheory_KB_BlockEvaluationBounds_Aev_apply
import Theorems.hex_ac.hex_7e.Thm_PositivityTheory_KB_BlockInvariants_ev_stab
import Theorems.hex_cc.hex_71.Thm_PositivityTheory_KB_BlockInvariants_ext_one
import Theorems.hex_ed.hex_d3.Thm_PositivityTheory_KB_BlockInvariants_ext_uniq
import Theorems.hex_41.hex_8e.Thm_PositivityTheory_KB_BlockInvariants_fInv_ext
import Theorems.hex_7c.hex_85.Thm_PositivityTheory_KB_BlockInvariants_intP_congr
import Theorems.hex_d2.hex_f9.Thm_PositivityTheory_KB_BlockInvariants_padL_one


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
theorem _root_.solution (hWP : WPad) (hWI : WInv) (hTS : TStab) (hPS : PStab) {n n' q : ℕ} (h : n ≤ n') (x : Pat L q)
    (z : Chn (Gm L n) q) : Aev n' x (cmap (stab (𝓞 L) n n' h) q z) = Aev n x z := by
  rw [Aev_apply, Aev_apply, ev_stab hTS]
  congr 1
  refine intP_congr fun p hp => ?_
  rw [ext_uniq (hPS L n n' _ h _ (fInv_ext (hWI L n' _ x))) hp]
  congr 1
  simp only [pullF]
  rw [padL_one, ext_one (hWI L n' _ x), hWP L n n' _ h x]
end PositivityTheory.KB.BlockEvaluationBounds

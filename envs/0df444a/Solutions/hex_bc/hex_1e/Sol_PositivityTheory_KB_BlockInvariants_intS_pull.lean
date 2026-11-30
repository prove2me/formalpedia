-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.intS_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:18:12.023135+00:00
-- url     : https://prove2.me/submissions/65314774-a346-4f63-9b85-3f78adc1de1b

import Definitions.hex_e5.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PadMHerm
import Definitions.hex_6e.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_SimplexCompact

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
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.BlockInvariants
theorem _root_.solution {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
    [NormedSpace ℝ V'] {q : ℕ} (ω : Form V' q) (P : V →L[ℝ] V') (e : V') (y : Fin (q + 1) → V) :
    intS ω (fun j => P (y j) + e) = intS (pullF ω P e) y := by
  unfold intS pullF
  congr 1
  funext t
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  · simp only [map_add, map_sum, map_sub, map_smul, add_sub_add_right_eq_sub]
    abel
  · funext j
    simp
end PositivityTheory.KB.BlockInvariants

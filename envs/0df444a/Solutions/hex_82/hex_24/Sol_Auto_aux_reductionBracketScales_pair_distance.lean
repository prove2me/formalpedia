-- Prove2me | solution 1 for Auto.aux_reductionBracketScales_pair_distance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:49:08.899933+00:00
-- url     : https://prove2.me/submissions/c3d4a515-7801-4664-8aa3-a5d005d1015d

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_6c.hex_7a.Thm_Auto_aux_reductionBracketScales_distance
public import Theorems.hex_a2.hex_4a.Thm_Auto_sequenceDistance_comm
public import Theorems.hex_3f.hex_dd.Thm_Auto_sequenceDistance_triangle


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (D : ReductionData) (h : ℕ)
    (b : ReductionScaleTriple D.a × Fin 8) :
    sequencePairDistance (aux_reductionBracketScales D h b) ≤
      ((2 * (1 + h) : ℕ) : WithTop ℕ) := by
  unfold sequencePairDistance
  calc
    SequenceDistance (aux_reductionBracketScales D h b 0)
        (aux_reductionBracketScales D h b 1) ≤
        SequenceDistance (aux_reductionBracketScales D h b 0) D.a +
          SequenceDistance D.a (aux_reductionBracketScales D h b 1) :=
      sequenceDistance_triangle _ _ _
    _ = SequenceDistance D.a (aux_reductionBracketScales D h b 0) +
          SequenceDistance D.a (aux_reductionBracketScales D h b 1) := by
      rw [sequenceDistance_comm (aux_reductionBracketScales D h b 0) D.a]
    _ ≤ ((1 + h : ℕ) : WithTop ℕ) + ((1 + h : ℕ) : WithTop ℕ) :=
      add_le_add (aux_reductionBracketScales_distance D h b 0)
        (aux_reductionBracketScales_distance D h b 1)
    _ = ((2 * (1 + h) : ℕ) : WithTop ℕ) := by
      norm_cast
      ring
end Auto

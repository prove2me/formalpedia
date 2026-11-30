-- Prove2me | solution 1 for GlobalTheory.Mom.Ex.idx_top_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:46:02.23922+00:00
-- url     : https://prove2.me/submissions/1109755e-c6b5-4c38-99e5-eda7900362f9

import Definitions.hex_a8.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SubsingletonIdxZero
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Matrix MeasureTheory Finset Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Mom
attribute [instance] HRep.nG HRep.iP
open GlobalTheory.Mom.Ex
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

section
variable {k r : ℕ}
theorem aux_ne : Nonempty (Idx k r (2 * r + k + 1)) :=
  ⟨⟨Finset.univ, by simp⟩⟩
theorem aux_sub : Subsingleton (Idx k r (2 * r + k + 1)) := by
  refine ⟨fun I J => Subtype.ext ?_⟩
  have h : ∀ I : Idx k r (2 * r + k + 1), I.1 = Finset.univ := fun I =>
    Finset.eq_univ_of_card _ (by rw [I.2, Fintype.card_fin])
  rw [h I, h J]
end
attribute [local instance] aux_sub
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Mom
attribute [instance] HRep.nG HRep.iP
variable {k r : ℕ}
open GlobalTheory.Mom.Ex
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
attribute [local instance] subsingleton_idx_top
theorem _root_.solution : Nonempty (Idx k r (2 * r + k + 1))  := by
  exact aux_ne


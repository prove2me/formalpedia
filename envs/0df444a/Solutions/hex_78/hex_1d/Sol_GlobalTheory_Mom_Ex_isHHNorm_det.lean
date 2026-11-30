-- Prove2me | solution 1 for GlobalTheory.Mom.Ex.isHHNorm_det
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:45:38.763534+00:00
-- url     : https://prove2.me/submissions/3d13d85c-4328-4985-98e8-bcc947a48880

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
theorem _root_.solution (μ : Fin (2 * r + k + 1) → ℝ) :
    IsHHNorm (detRep k r) false (2 * r + k + 1) μ (fun _ y _ => y) epsI  := by
  refine ⟨fun I => ?_, fun I x _ y _ => ?_, fun I J h => absurd (@Subsingleton.elim _ aux_sub I J) h⟩
  · unfold GlobalTheory.Mom.epsI
    refine Finset.prod_induction _ (fun z : ℝ => z = 1 ∨ z = -1) ?_ (Or.inl rfl) ?_
    · rintro a b (rfl | rfl) (rfl | rfl) <;> norm_num
    · intro a _
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
  · show (∑ J : Idx k r (2 * r + k + 1), (epsI J : ℂ) * ⟪(y : ℂ), (x : ℂ)⟫_ℂ) = (epsI I : ℂ) * ⟪(y : ℂ), (x : ℂ)⟫_ℂ
    exact Finset.sum_eq_single_of_mem I (Finset.mem_univ _) (fun J _ h => absurd (@Subsingleton.elim _ aux_sub J I) h)


-- Prove2me | solution 1 for GlobalTheory.HomStab.FacePerm.pm_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:49:03.819294+00:00
-- url     : https://prove2.me/submissions/eb69a211-9ef1-40a1-b7bc-dc16f0299822

import Mathlib
import Definitions.hex_7b.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_MemSplitSeqIff
import Definitions.hex_75.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_KAcyclicHomology
import Definitions.hex_a2.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_FaceStdSeqGLConjugateCommutingStab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits GlobalTheory.HomStab GlobalTheory.SeqCx UpperTheory.V.KL
noncomputable section
open scoped Matrix
open GlobalTheory GlobalTheory.HomStab GlobalTheory.HomStab.FacePerm
variable (R : Type) [CommRing R] {n : ℕ}
namespace GlobalTheory.HomStab.FacePerm
theorem _root_.solution (f : Fin n → Fin n) (k : Fin n) :
    pm R f *ᵥ (fun a : Fin n => if a = k then (1 : R) else 0) = fun a => if a = f k then 1 else 0 := by
  funext a
  simp only [pm, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases h : a = f k
  · simp [h]
  · simp [h, Ne.symm h]
end GlobalTheory.HomStab.FacePerm

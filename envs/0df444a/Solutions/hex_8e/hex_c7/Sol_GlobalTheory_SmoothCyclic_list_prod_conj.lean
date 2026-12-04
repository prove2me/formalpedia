-- Prove2me | solution 1 for GlobalTheory.SmoothCyclic.list_prod_conj
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T20:46:42.740348+00:00
-- url     : https://prove2.me/submissions/969e35fc-fff1-47d2-b76f-2a0a4898b6bf

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_ff.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVecLowKSub
import Definitions.hex_89.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousWordTranslate
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ContDiff Topology InnerProductSpace
open GlobalTheory GlobalTheory.SmoothCyclic
open Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GardingVec GlobalTheory.LowTypeRestriction
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
theorem solution {A B : Matrix (Fin n) (Fin n) ℂ} (hAB : A * B = 1) (l : List (Matrix (Fin n) (Fin n) ℂ)) :
    (l.map fun a => A * a * B).prod = A * l.prod * B := by
  have hBA : B * A = 1 := mul_eq_one_comm.1 hAB
  induction l with
  | nil => simp [hAB]
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.prod_cons]
    calc A * x * B * (A * l.prod * B) = A * x * (B * A) * l.prod * B := by
          simp only [Matrix.mul_assoc]
      _ = A * (x * l.prod) * B := by rw [hBA, Matrix.mul_one]; simp only [Matrix.mul_assoc]

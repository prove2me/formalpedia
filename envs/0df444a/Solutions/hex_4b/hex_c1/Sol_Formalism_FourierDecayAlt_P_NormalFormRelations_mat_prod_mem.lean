-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.mat_prod_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:44:49.046291+00:00
-- url     : https://prove2.me/submissions/443daaba-070d-4e47-b0af-2d663a11fd53

import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
import Definitions.hex_5d.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_ModelLoc
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
noncomputable section
variable {P : M.Par}
variable {L : LevelData (MA.A P (MA.DQ P)) P.r}
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution {A : Type} [Ring A] [Algebra ℂ A] (B : Subalgebra ℂ A) (l : List (Matrix (Fin 2) (Fin 2) A))
    (h : ∀ X ∈ l, ∀ i j, X i j ∈ B) : ∀ i j, l.prod i j ∈ B := by
  induction l with
  | nil =>
    intro i j
    rw [List.prod_nil, Matrix.one_apply]
    split_ifs
    exacts [B.one_mem, B.zero_mem]
  | cons X l ih =>
    intro i j
    rw [List.prod_cons, Matrix.mul_apply]
    exact B.sum_mem fun k _ => B.mul_mem (h X List.mem_cons_self i k)
      (ih (fun Y hY => h Y (List.mem_cons_of_mem _ hY)) k j)
end Formalism.FourierDecayAlt.P.NormalFormRelations

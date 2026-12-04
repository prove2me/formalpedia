-- Prove2me | solution 2 for Formalism.L2.SG.RealObj.InfCut.PtRepPf.Fr.gf
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T18:02:34.714487+00:00
-- url     : https://prove2.me/submissions/1d03fdca-f99c-4598-b70f-e1db59c92eae

import Mathlib
import Definitions.hex_7b.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPfA
import Definitions.hex_f1.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPfB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.MainNotions.S
open scoped ComplexOrder
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.PtRepPf
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
variable {n : ℕ} (ε : Fin n → Bool)
variable {ε}
open Formalism.L2.SG.RealObj.InfCut.PtRepPf.Fr
variable {r k : ℕ} (F : Fr ε r k)
theorem solution (a b : Fin (r + 1)) :
    hJ ε (fam F.e F.z a) (fam F.e F.z b) = if a = Fin.last r ∧ b = Fin.last r then -(F.T : ℂ) else 0 := by
  refine Fin.lastCases ?_ (fun i => ?_) a <;> refine Fin.lastCases ?_ (fun j => ?_) b <;>
    simp only [fam, Fin.snoc_last, Fin.snoc_castSucc] <;>
    first
    | (rw [F.zz]; simp)
    | (rw [← hJ_conj, F.ez _, star_zero]; simp [Fin.castSucc_ne_last])
    | (rw [F.ez _]; simp [Fin.castSucc_ne_last])
    | (rw [F.ee]; simp [Fin.castSucc_ne_last])

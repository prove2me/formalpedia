-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.PtRepPf.Fr.Fv_fam
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T18:02:38.145819+00:00
-- url     : https://prove2.me/submissions/6b8673bc-d64c-4ce2-8b89-a61f91a37a1d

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
theorem solution (a b : Fin (r + 1)) : hJ ε (F.Fv a) (fam F.e F.z b) = if a = b then 1 else 0 := by
  have hT : (F.T : ℂ) ≠ 0 := by exact_mod_cast F.T_pos.ne'
  refine Fin.lastCases ?_ (fun i => ?_) a <;> refine Fin.lastCases ?_ (fun j => ?_) b <;>
    simp only [Fv, fam, Fin.snoc_last, Fin.snoc_castSucc]
  · unfold zd
    rw [hJ_smul_left, F.zz, show star (-(F.T : ℂ)⁻¹) = -(F.T : ℂ)⁻¹ by simp [Complex.conj_ofReal],
      neg_mul_neg, inv_mul_cancel₀ hT]
    simp
  · unfold zd
    rw [hJ_smul_left, ← hJ_conj, F.ez j, star_zero, mul_zero]
    simp [(Fin.castSucc_ne_last j).symm]
  · rw [F.fz i]
    simp [Fin.castSucc_ne_last]
  · rw [← hJ_conj, F.ef j i]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h, Fin.castSucc_inj]

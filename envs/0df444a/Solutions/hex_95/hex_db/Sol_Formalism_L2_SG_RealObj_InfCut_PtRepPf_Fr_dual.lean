-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.PtRepPf.Fr.dual
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T18:03:26.680539+00:00
-- url     : https://prove2.me/submissions/6da4396f-c173-4b3a-b52e-5c56831dfb2b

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
theorem solution (j i : Ix r k) : hJ ε (F.dv j) (F.bv i) = if j = i then 1 else 0 := by
  have hT : (F.T : ℂ) ≠ 0 := by exact_mod_cast F.T_pos.ne'
  have hsc : star (-(F.T : ℂ)⁻¹) = -(F.T : ℂ)⁻¹ := by simp [Complex.conj_ofReal]
  have hfe : ∀ a b, hJ ε (F.fd a) (F.e b) = if a = b then 1 else 0 := by
    intro a b
    rw [← hJ_conj, F.ef b a]
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]
  have hze : ∀ a, hJ ε F.z (F.e a) = 0 := fun a => by rw [← hJ_conj, F.ez a, star_zero]
  have hzf : ∀ a, hJ ε F.z (F.fd a) = 0 := fun a => by rw [← hJ_conj, F.fz a, star_zero]
  have hwe : ∀ i a, hJ ε (F.wb i) (F.e a) = 0 := fun i a => by rw [← hJ_conj, F.ew a i, star_zero]
  have hwf : ∀ i a, hJ ε (F.wb i) (F.fd a) = 0 := fun i a => by rw [← hJ_conj, F.fw a i, star_zero]
  have hwz : ∀ i, hJ ε (F.wb i) F.z = 0 := fun i => by rw [← hJ_conj, F.zw i, star_zero]
  have hzd : ∀ y, hJ ε F.zd y = -(F.T : ℂ)⁻¹ * hJ ε F.z y := fun y => by
    unfold zd
    rw [hJ_smul_left, hsc]
  have hzz : -(F.T : ℂ)⁻¹ * -(F.T : ℂ) = 1 := by rw [neg_mul_neg, inv_mul_cancel₀ hT]
  rcases j with (j | j) | (u | j) <;> rcases i with (i | i) | (v | i) <;>
    simp [dv, bv, hfe, hze, hzf, hwe, hwf, hwz, hzd, hzz, F.ee, F.ff, F.ef, F.ez, F.fz, F.ew, F.fw,
      F.zw, F.ww, F.zz]

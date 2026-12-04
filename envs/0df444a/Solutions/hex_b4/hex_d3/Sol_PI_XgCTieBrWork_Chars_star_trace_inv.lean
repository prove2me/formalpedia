-- Prove2me | solution 1 for PI.XgCTieBrWork.Chars.star_trace_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:36:16.423597+00:00
-- url     : https://prove2.me/submissions/69d1d3f9-e385-4e7e-a9d0-38c89141dd98

import Mathlib
import Definitions.hex_1f.hex_b2.Def_Formalism_PeriodIntegrals_XgCTieBr
import Definitions.hex_8f.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IrreducibleFinrankOne_IrrOfFinrankOne
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open scoped ComplexOrder Matrix
noncomputable section
open PI PI.XgCTieBrWork PI.XgCTieBrWork.Chars
variable {G : Type} [Group G]
namespace PI.XgCTieBrWork.Chars
theorem _root_.solution [Fintype G] {n : ℕ} (ρ : G →* GL (Fin n) ℂ) (g : G) :
    star (Matrix.trace ((ρ g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) =
      Matrix.trace ((ρ g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
  classical
  set A : G → Matrix (Fin n) (Fin n) ℂ := fun h => ((ρ h : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) with hA
  have hmul : ∀ a b, A a * A b = A (a * b) := fun a b => by simp [hA, map_mul]
  have hone : A 1 = 1 := by simp [hA]
  have hinj : ∀ h, Function.Injective (A h).mulVec := fun h v w hvw => by
    have := congrArg (A h⁻¹).mulVec hvw
    simpa [Matrix.mulVec_mulVec, hmul, hone] using this
  set H : Matrix (Fin n) (Fin n) ℂ := ∑ h, (A h)ᴴ * A h with hH
  have hpd : H.PosDef :=
    Matrix.posDef_sum Finset.univ_nonempty fun h _ => Matrix.PosDef.conjTranspose_mul_self _ (hinj h)
  have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hpd.isUnit
  have key : (A g)ᴴ * H * A g = H := by
    rw [hH, Finset.mul_sum, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => ?_
    rw [Equiv.coe_mulRight, ← hmul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have e1 : (A g)ᴴ * H = H * A g⁻¹ := by
    calc (A g)ᴴ * H = (A g)ᴴ * H * (A g * A g⁻¹) := by rw [hmul, mul_inv_cancel, hone, Matrix.mul_one]
      _ = H * A g⁻¹ := by rw [← Matrix.mul_assoc, key]
  have key2 : (A g)ᴴ = H * A g⁻¹ * H⁻¹ := by
    calc (A g)ᴴ = (A g)ᴴ * H * H⁻¹ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
      _ = H * A g⁻¹ * H⁻¹ := by rw [e1]
  show star (Matrix.trace (A g)) = Matrix.trace (A g⁻¹)
  rw [← Matrix.trace_conjTranspose, key2, Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
end PI.XgCTieBrWork.Chars

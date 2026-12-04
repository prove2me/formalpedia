-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiMoveP.rat_of_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:37:40.290817+00:00
-- url     : https://prove2.me/submissions/ebe60fc7-12d3-4b8a-bd9b-d76fd50f1460

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Xf Formalism.L2.PairingIndexBounds.Xf.XiMoveP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Xf.XiOneP
variable {p : ℕ} [hp : Fact p.Prime] {r : ℕ}
namespace Formalism.L2.PairingIndexBounds.Xf.XiMoveP
theorem _root_.solution (Cm : Matrix (Fin r) (Fin r) ℂ_[p]) (X : Fin r → Fin r → ℤ_[p]) (n : ℕ)
    (h : ∀ i l, ∑ j, Cm i j * zc (X j l) = if i = l then (p : ℂ_[p]) ^ n else 0)
    (hC : ∀ i j, ‖Cm i j‖ ≤ 1) : ∃ Y : Fin r → Fin r → ℤ_[p], ∀ i j, Cm i j = zc (Y i j) := by
  let al := algebraMap ℚ_[p] ℂ_[p]
  let Xq : Matrix (Fin r) (Fin r) ℚ_[p] := fun j l => (X j l : ℚ_[p])
  have hp0 : (p : ℂ_[p]) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  have hmul : Cm * Xq.map al = ((p : ℂ_[p]) ^ n) • (1 : Matrix (Fin r) (Fin r) ℂ_[p]) := by
    ext i l
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    exact h i l
  have hdet : Xq.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at h1
    have h2 : (Xq.map al).det = al Xq.det := (RingHom.map_det al Xq).symm
    rw [h2, h0, map_zero, mul_zero] at h1
    exact pow_ne_zero _ hp0 h1.symm
  have hinv : Xq * Xq⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  have hinv' : Xq.map al * (Xq⁻¹).map al = 1 := by
    rw [← Matrix.map_mul, hinv, Matrix.map_one al (map_zero al) (map_one al)]
  have hCm : Cm = ((p : ℂ_[p]) ^ n) • (Xq⁻¹).map al := by
    calc Cm = Cm * (Xq.map al * (Xq⁻¹).map al) := by rw [hinv', mul_one]
      _ = _ := by rw [← mul_assoc, hmul, Matrix.smul_mul, one_mul]
  have hval : ∀ i j, Cm i j = al ((p : ℚ_[p]) ^ n * Xq⁻¹ i j) := by
    intro i j
    rw [hCm, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_pow, map_natCast]
  have hnorm : ∀ i j, ‖(p : ℚ_[p]) ^ n * Xq⁻¹ i j‖ ≤ 1 := by
    intro i j
    have := hC i j
    rw [hval] at this
    rwa [show al ((p : ℚ_[p]) ^ n * Xq⁻¹ i j) = (((p : ℚ_[p]) ^ n * Xq⁻¹ i j : ℚ_[p]) : ℂ_[p]) from rfl,
      PadicComplex.norm_extends'] at this
  exact ⟨fun i j => ⟨_, hnorm i j⟩, fun i j => hval i j⟩
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP

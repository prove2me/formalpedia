-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.lift_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:50:39.504024+00:00
-- url     : https://prove2.me/submissions/ceb43e36-e055-4fc6-aac6-088c358efce3

import Definitions.hex_86.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_PhiMulVec
import Definitions.hex_22.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_WbPartOfInWb
import Theorems.hex_5f.hex_cb.Thm_PI_UnitaryGroupMassFormula_GsFr_Lm_mulVec
import Theorems.hex_01.hex_f0.Thm_PI_UnitaryGroupMassFormula_GsFr_fv_X
import Theorems.hex_d4.hex_3b.Thm_PI_UnitaryGroupMassFormula_GsFr_ginv_cancel
import Theorems.hex_49.hex_42.Thm_PI_UnitaryGroupMassFormula_GsFr_hH_sq
import Theorems.hex_a5.hex_ab.Thm_PI_UnitaryGroupMassFormula_GsFr_herm_prW_r
import Theorems.hex_fb.hex_55.Thm_PI_UnitaryGroupMassFormula_GsFr_inv_uh

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
namespace PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
section loca2
variable {k r : ℕ}
private lemma herm_GV_lemma {y : B.Mat k r} (hy : y ∈ B.GV k r) (v w : Fin (2 * r + k + 1) → ℂ) :
    herm (Hpk k r) (y *ᵥ v) (y *ᵥ w) = herm (Hpk k r) v w := by
  have h1 : y * y⁻¹ = 1 := by
    ext i j
    have := congrFun (ginv_cancel hy (Pi.single j 1)) i
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply, Matrix.one_apply, eq_comm]
      using this
  have h2 : y⁻¹ * y = 1 := by
    first
      | exact mul_eq_one_comm.mp h1
      | exact Matrix.mul_eq_one_comm.1 h1
      | exact Matrix.nonsing_inv_mul y
          (IsUnit.of_mul_eq_one _ (by rw [← Matrix.det_mul, h1, Matrix.det_one]))
  have h3 : yᴴ * Hpk k r = Hpk k r * y⁻¹ := by
    rw [inv_uh hy, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hH_sq, Matrix.one_mul]
  unfold herm
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h3,
    Matrix.mul_assoc, h2, Matrix.mul_one]
end loca2
end PI.UnitaryGroupMassFormula.GsFr
end
end

set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ}
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution {z z' : Fin (2 * r + k + 1) → ℂ} (D0 : GfBaseD k r z z') {y : B.Mat k r}
    (hy : y ∈ B.GV k r) {t : ℝ} (hom' : omW' k r z z' y = (t : ℂ) • D0.nu') {u : Fin (2 * r + k + 1) → ℂ}
    (hu : u ∈ D0.U0) : Lm k r z z' y *ᵥ u - u ∈ Xsp k r := by
  have hu' := (D0.isotropic_subspace_eq_primed u).1 hu
  have hgl : gam k r z z' y u (Fin.last r) = 0 := by
    have hsum : ∑ a, (Zhat k r z z' y).adjugate (Fin.last r) a * wv k r z y u a =
        herm (Hpk k r) (y *ᵥ u) (xcofL k r z z' y) := by
      simp only [xcofL, wv, herm, star_sum, star_smul, sum_dotProduct, smul_dotProduct, star_star,
        smul_eq_mul]
    have hun := herm_GV_lemma hy u (y⁻¹ *ᵥ xcofL k r z z' y)
    rw [ginv_cancel hy] at hun
    have hpr := herm_prW_r hu'.1 (y⁻¹ *ᵥ xcofL k r z z' y)
    have hom : herm (Hpk k r) u (omW' k r z z' y) = 0 := by
      have h0 := hu'.2
      rw [hom']
      unfold herm at h0 ⊢
      rw [star_smul, smul_dotProduct, h0, smul_zero]
    have hmv : ((Zhat k r z z' y).adjugate *ᵥ wv k r z y u) (Fin.last r) = 0 := by
      change ∑ a, (Zhat k r z z' y).adjugate (Fin.last r) a * wv k r z y u a = 0
      rw [hsum, hun, ← hpr]
      exact hom
    simp [gam, hmv]
  rw [Lm_mulVec, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun c _ => ?_
  by_cases hc : c = Fin.last r
  · subst hc
    rw [hgl, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (fv_X z' c hc)
end PI.UnitaryGroupMassFormula.GsFr

-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_fderiv_fderiv_phi_b5d54352711f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:30:56.468162+00:00
-- url     : https://prove2.me/submissions/77a7e2cc-e9a4-44fe-9433-2cab695fbef6

import Mathlib
import Definitions.hex_08.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqLevi
import Definitions.hex_4e.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLeviFSInvariant
import Theorems.hex_f0.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_reInner_comm_3cc7d3318c2e
import Theorems.hex_07.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_reInner_self_0242471cdda2
import Theorems.hex_61.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_continuous_sqSum_4bba3560ccc0
import Theorems.hex_66.hex_12.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_hasFDerivAt_sqSum_f24284c81854
import Theorems.hex_ed.hex_98.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_hasFDerivAt_phi_862cc363875d
import Theorems.hex_dc.hex_73.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_contDiffAt_phi_c229ff7c54de

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo Filter Topology ComplexConjugate
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.LeviFSInvariant
variable {J : Type} [Fintype J]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.LeviFSInvariant
theorem _root_.solution {z : J → ℂ} (hz : sqSum z ≠ 0) (u : J → ℂ) :
    fderiv ℝ (fderiv ℝ phi) z u u =
      sqSum u / sqSum z - 2 * reInner z u ^ 2 / sqSum z ^ 2 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ phi) z :=
    ((contDiffAt_phi hz (n := 2)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  have h1 : fderiv ℝ (fderiv ℝ phi) z u u = fderiv ℝ (fun z' => fderiv ℝ phi z' u) z u := by
    rw [fderiv_clm_apply hd (differentiableAt_const u)]
    simp
  have hopen : IsOpen {z' : J → ℂ | sqSum z' ≠ 0} := isOpen_ne_fun continuous_sqSum continuous_const
  have heq : (fun z' => fderiv ℝ phi z' u) =ᶠ[𝓝 z]
      fun z' => reInner u z' * ((fun x : ℝ => x⁻¹) ∘ sqSum) z' := by
    filter_upwards [hopen.mem_nhds hz] with z' hz'
    rw [(hasFDerivAt_phi hz').fderiv]
    simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      reInner_comm z' u]
    ring
  have hinv := (hasFDerivAt_inv hz).comp z (hasFDerivAt_sqSum z)
  have hG := (reInner u).hasFDerivAt.mul hinv
  rw [h1, heq.fderiv_eq]
  rw [show (fun z' => reInner u z' * ((fun x : ℝ => x⁻¹) ∘ sqSum) z') =
    (⇑(reInner u) * ((fun x : ℝ => x⁻¹) ∘ sqSum)) from rfl, hG.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
    smul_eq_mul, ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, reInner_self, reInner_comm u z]
  field_simp
  ring
end GroundTheory.Heights₂.Heights.HilbertSamuel.LeviFSInvariant

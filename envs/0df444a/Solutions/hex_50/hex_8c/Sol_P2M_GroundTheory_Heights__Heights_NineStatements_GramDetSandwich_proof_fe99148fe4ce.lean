-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_GramDetSandwich_proof_fe99148fe4ce
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:55:34.642803+00:00
-- url     : https://prove2.me/submissions/073eb677-f503-423a-b2ea-0640bd091d97

import Mathlib
import Definitions.hex_76.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_GramDetSandwich
import Definitions.hex_2e.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_DetIneq
import Definitions.hex_6e.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PGramDetSandwich
import Theorems.hex_0e.hex_47.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_GramDetSandwich_loewner_inv_2ecffa77a8a1
import Theorems.hex_97.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_GramDetSandwich_re_det_ofReal_smul_82b730886ab2
import Theorems.hex_ba.hex_74.Thm_P2M_GroundTheory_Heights__Heights_MCDet_re_det_mono_86d278754b58


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open Matrix
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace GroundTheory.Heights₂.Heights.NineStatements
namespace GramDetSandwich
theorem _root_.solution : GramDetSandwich.Statement := by
  intro N k H A c M hc hH h1 h2
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have e1 : Aᴴ * A = 0 := by ext i j; simp [Matrix.mul_apply]
    have e2 : Aᴴ * H * A = 0 := by ext i j; simp [Matrix.mul_apply]
    rw [e1, e2]
    rcases k with _ | k
    · simp
    · simp [det_zero]
  obtain ⟨hcM, hlo, hhi⟩ := GramDetSandwich.loewner_inv hN H c M hc hH h1 h2
  have hM : 0 < M := hc.trans_le hcM
  have hG : (Aᴴ * A).PosSemidef := posSemidef_conjTranspose_mul_self A
  have hlo' : (Aᴴ * H * A - ((M⁻¹ : ℝ) : ℂ) • (Aᴴ * A)).PosSemidef := by
    have := hlo.conjTranspose_mul_mul_same A
    rwa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at this
  have hhi' : (((c⁻¹ : ℝ) : ℂ) • (Aᴴ * A) - Aᴴ * H * A).PosSemidef := by
    have := hhi.conjTranspose_mul_mul_same A
    rwa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at this
  have k1 := MCDet.re_det_mono (hG.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hM.le))) hlo'
  have k2 := MCDet.re_det_mono (hH.posSemidef.conjTranspose_mul_mul_same A) hhi'
  simp only [RCLike.re_to_complex] at k1 k2
  rw [GramDetSandwich.re_det_ofReal_smul] at k1 k2
  exact ⟨k1, k2⟩
end GramDetSandwich
end GroundTheory.Heights₂.Heights.NineStatements

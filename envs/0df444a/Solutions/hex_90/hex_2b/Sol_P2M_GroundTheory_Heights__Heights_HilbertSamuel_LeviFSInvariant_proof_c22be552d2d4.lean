-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_proof_c22be552d2d4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:42:13.312982+00:00
-- url     : https://prove2.me/submissions/0a746688-ab91-458e-87dc-2867e792faeb

import Mathlib
import Definitions.hex_08.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqLevi
import Definitions.hex_4e.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLeviFSInvariant
import Theorems.hex_90.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_leviForm_phi_64eb2bfabf46
import Theorems.hex_3d.hex_76.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_herm_self_b8511a32a255
import Theorems.hex_17.hex_94.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_reInner_sq_add_8479aac87418
import Theorems.hex_23.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_herm_smul_left_0ea5c82c23b8
import Theorems.hex_db.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_herm_add_right_d827526ba856
import Theorems.hex_53.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_herm_add_left_e15147f259c9
import Theorems.hex_d0.hex_83.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_herm_smul_right_c7df6f398f8b
import Theorems.hex_c3.hex_76.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_sqSum_ne_zero_0bd93f67c4f5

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
open LeviFSInvariant
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace LeviFSInvariant
theorem _root_.solution : LeviFSInvariant.Statement := by
  intro M _ a b c μ ha hc
  have hf : (fun u : M → ℂ => Real.log (∑ j, ‖u j‖ ^ 2) / 2) = phi := by
    funext u
    simp only [phi, sqSum]
    ring
  have hca : c • a ≠ 0 := smul_ne_zero hc ha
  rw [hf, leviForm_phi (sqSum_ne_zero hca), leviForm_phi (sqSum_ne_zero ha)]
  have hS : sqSum (c • a) = ‖c‖ ^ 2 * sqSum a := by
    apply Complex.ofReal_injective
    rw [← herm_self, herm_smul_left, herm_smul_right, herm_self]
    push_cast
    rw [← Complex.conj_mul']
    ring
  have key : ∀ a b : M → ℂ,
      ((sqSum a * sqSum b - (reInner a b ^ 2 + reInner a (Complex.I • b) ^ 2) : ℝ) : ℂ) =
        herm a a * herm b b - herm a b * herm b a := by
    intro a b
    rw [Complex.ofReal_sub, Complex.ofReal_mul, reInner_sq_add, herm_self, herm_self]
  have hN' : herm (c • a) (c • a) * herm (c • b + μ • a) (c • b + μ • a) -
      herm (c • a) (c • b + μ • a) * herm (c • b + μ • a) (c • a) =
      (((‖c‖ ^ 2) ^ 2 : ℝ) : ℂ) * (herm a a * herm b b - herm a b * herm b a) := by
    simp only [herm_add_left, herm_add_right, herm_smul_left, herm_smul_right]
    push_cast
    rw [← Complex.conj_mul']
    ring
  have hN : sqSum (c • a) * sqSum (c • b + μ • a) -
      (reInner (c • a) (c • b + μ • a) ^ 2 + reInner (c • a) (Complex.I • (c • b + μ • a)) ^ 2) =
      (‖c‖ ^ 2) ^ 2 * (sqSum a * sqSum b - (reInner a b ^ 2 + reInner a (Complex.I • b) ^ 2)) := by
    apply Complex.ofReal_injective
    rw [key, Complex.ofReal_mul, key, hN']
  rw [hN, hS]
  have hc2 : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  field_simp
end LeviFSInvariant
end GroundTheory.Heights₂.Heights.HilbertSamuel

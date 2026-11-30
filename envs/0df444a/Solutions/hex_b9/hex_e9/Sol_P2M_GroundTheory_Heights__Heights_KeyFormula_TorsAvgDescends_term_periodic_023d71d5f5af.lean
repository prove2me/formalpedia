-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_term_periodic_023d71d5f5af
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:24:14.077253+00:00
-- url     : https://prove2.me/submissions/773e2280-c895-4b65-9211-80edc7c2fceb

import Mathlib
import Definitions.hex_98.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_TorsionAverage
import Definitions.hex_0c.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PTorsAvgDescends
import Theorems.hex_c1.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_latVec_add_ed5c75a7edc0
import Theorems.hex_f8.hex_00.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_latVec_smul_3c618168d1a7
import Theorems.hex_05.hex_da.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_autL_ne_zero_f638619cb253
import Theorems.hex_b2.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_section_latVec_d4dfccf0e577
import Theorems.hex_52.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_autL_cocycle_1abb6fc03a65
import Theorems.hex_a2.hex_55.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_autL_mul_c5439d2834af

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.KeyFormula
open Complex Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.KeyFormula.TorsAvgDescends
open RigSymForm
variable (P : RigSymForm ℂ)
namespace GroundTheory.Heights₂.Heights.KeyFormula.TorsAvgDescends
theorem _root_.solution {N m : ℕ} (hm : (m : ℂ) ≠ 0) {F : P.Fn}
    (hF : F ∈ thetaSec P.pt P.ch (N * m ^ 2)) (u v k l : Fin P.g → ℤ) (z : Fin P.g → ℂ) :
    term P N m F (u + (m : ℤ) • k) (v + (m : ℤ) • l) z = term P N m F u v z := by
  unfold term
  have e1 : (m : ℂ) • z + P.latVec u v = (m : ℂ) • (z + (m : ℂ)⁻¹ • P.latVec u v) := by
    rw [smul_add, smul_inv_smul₀ hm]
  have e2 : z + (m : ℂ)⁻¹ • P.latVec (u + (m : ℤ) • k) (v + (m : ℤ) • l) =
      (z + (m : ℂ)⁻¹ • P.latVec u v) + P.latVec k l := by
    rw [latVec_add, latVec_smul, smul_add, inv_smul_smul₀ hm, add_assoc]
  rw [e2, add_comm u, add_comm v, autL_cocycle, e1, autL_mul, section_latVec P hF]
  have h1 := autL_ne_zero P (N * m ^ 2) k l (z + (m : ℂ)⁻¹ • P.latVec u v)
  rw [mul_inv, mul_assoc, mul_left_comm, inv_mul_cancel_left₀ h1]
end GroundTheory.Heights₂.Heights.KeyFormula.TorsAvgDescends

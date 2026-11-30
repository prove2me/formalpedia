-- Prove2me | solution 1 for LateralTheory.E.LeafNormalModelPf.LeafNormalModel_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:07:45.711148+00:00
-- url     : https://prove2.me/submissions/2774229c-4aee-4af1-a142-98bbbb8dbb9c

import Definitions.hex_5c.hex_5e.Def_Development_EtaleCohomology_EtaleSheaves_LeafModelCurveCut
import Definitions.hex_a2.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafNormalModelPf
import Theorems.hex_ce.hex_07.Thm_LateralTheory_E_LeafNormalModelPf_valuation_covers
import Theorems.hex_06.hex_86.Thm_LateralTheory_E_LeafNormalModelPf_transcendental_inv
import Theorems.hex_2b.hex_2d.Thm_LateralTheory_E_LeafNormalModelPf_adjoin_inv_eq
import Theorems.hex_54.hex_80.Thm_LateralTheory_E_LeafNormalModelPf_ne_zero_of_transcendental
import Theorems.hex_9b.hex_03.Thm_LateralTheory_E_LeafNormalModelPf_self_mem_intCl
import Theorems.hex_94.hex_e7.Thm_LateralTheory_E_LeafNormalModelPf_LeafIntClosureLoc_of
import Theorems.hex_36.hex_89.Thm_LateralTheory_E_LeafNormalModelPf_integral_closure_polynomial_elem_mul_inv_pow_mem_inv_closure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafNormalModelPf
namespace LateralTheory.E.LeafNormalModelPf
theorem _root_.solution (hA : LeafIntClosureAlg) (hC : LeafGlueProper) :
    LateralTheory.E.LeafModelCurveCut.ExistsNormalProperCurveModel := by
  intro Ω L _ _ _ u hu hfin
  have hu' := transcendental_inv hu
  have hfin' : FiniteDimensional (IntermediateField.adjoin Ω {u⁻¹}) L := by
    rw [adjoin_inv_eq (Ω := Ω) u]; exact hfin
  obtain ⟨a1, a2, a3, a4⟩ := hA Ω L u hu hfin
  obtain ⟨b1, b2, b3, b4⟩ := hA Ω L u⁻¹ hu' hfin'
  exact hC Ω L (intCl Ω u) (intCl Ω u⁻¹) u (ne_zero_of_transcendental hu) (self_mem_intCl u)
    (self_mem_intCl u⁻¹) a1 b1 a2 b2 a3 b3 a4 b4
    (LeafIntClosureLoc_of integral_closure_polynomial_elem_mul_inv_pow_mem_inv_closure Ω L u hu hfin) (fun V hΩ => valuation_covers u V hΩ)
end LateralTheory.E.LeafNormalModelPf

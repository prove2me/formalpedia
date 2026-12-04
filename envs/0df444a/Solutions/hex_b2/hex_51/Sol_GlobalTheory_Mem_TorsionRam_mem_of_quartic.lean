-- Prove2me | solution 1 for GlobalTheory.Mem.TorsionRam.mem_of_quartic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:10:32.292684+00:00
-- url     : https://prove2.me/submissions/c71b9b1d-c198-4f05-963d-055f3e29c9b7

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_09.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsLineOfAddAddEqZero
import Definitions.hex_ba.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NatCastMulFinrankMemDifferentIdeal
import Definitions.hex_7e.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvdDiscrTorsionField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld
open scoped nonZeroDivisors IntermediateField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.TorsionRam
open WeierstrassCurve WeierstrassCurve.Affine
variable {k : Type} [Field k] (V : ValuationSubring k)
namespace GlobalTheory.Mem.TorsionRam
theorem _root_.solution {c a b e f x : k} (hc0 : c ≠ 0) (hc : c⁻¹ ∈ V) (ha : a ∈ V) (hb : b ∈ V) (he : e ∈ V)
    (hf : f ∈ V) (h : c * x ^ 4 + a * x ^ 3 + b * x ^ 2 + e * x + f = 0) : x ∈ V := by
  rcases V.mem_or_inv_mem x with hx | hx
  · exact hx
  by_cases h0 : x = 0
  · exact h0 ▸ V.zero_mem
  have : x = -(c⁻¹ * (a + b * x⁻¹ + e * x⁻¹ ^ 2 + f * x⁻¹ ^ 3)) := by
    field_simp
    linear_combination h
  rw [this]
  exact neg_mem (mul_mem hc (add_mem (add_mem (add_mem ha (mul_mem hb hx)) (mul_mem he (pow_mem hx _)))
    (mul_mem hf (pow_mem hx _))))
end GlobalTheory.Mem.TorsionRam

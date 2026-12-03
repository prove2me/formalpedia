-- Prove2me | solution 1 for GlobalTheory.GaussExt.norm_coeff_zero_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:04:30.325154+00:00
-- url     : https://prove2.me/submissions/7039ac2d-f1cf-459b-be9c-195a9e3ca16b

import Mathlib
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Acris0TorsionFree
import Definitions.hex_8f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittVectorGaussNormUltrametricStatement
import Definitions.hex_05.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittVectorGaussNormMulStatement
import Definitions.hex_a3.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltNormUltrametricEqZeroStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_3b.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaussNormExtensionAcris
import Theorems.hex_c0.hex_cb.Thm_GlobalTheory_GaussExt_norm_l
import Theorems.hex_be.hex_13.Thm_GlobalTheory_RingBasics_mem_span_pow_OC
import Theorems.hex_02.hex_c4.Thm_SpanPowerIntegral_Bridge_RingBasics_mem_span_pow_OC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GaussExt
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc Filter Topology
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.GaussExt
theorem _root_.solution (x : Per.Ainf l) (hx : Per.θ l x = 0) :
    ‖(((x.coeff 0).untilt : Per.OC l) : ℂ_[l])‖ ≤ (l : ℝ)⁻¹ := by
  have h := WittVector.mk_fontaineTheta x
  rw [← PreTilt.mk_untilt_eq_coeff_zero, show WittVector.fontaineTheta (Per.OC l) l x = 0 from hx,
    map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem, ← pow_one (Ideal.span _),
    GlobalTheory.RingBasics.mem_span_pow_OC, pow_one, norm_l] at h
  exact h
end GlobalTheory.GaussExt

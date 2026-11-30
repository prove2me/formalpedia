-- Prove2me | solution 1 for GlobalTheory.ArcQ.Isolate.slice_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:48:12.123159+00:00
-- url     : https://prove2.me/submissions/ad8b02c5-d617-405b-b19c-3d63d4836d0e

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e4.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_BetaPf
import Definitions.hex_bc.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IntEqOfWeightedSumEqWithSmallErrors
import Theorems.hex_e3.hex_3d.Thm_GlobalTheory_ArcQ_Isolate_trace_re
import Theorems.hex_a9.hex_9f.Thm_GlobalTheory_ArcQ_Isolate_exists_den
import Theorems.hex_99.hex_fe.Thm_GlobalTheory_ArcQ_Isolate_im_zero
import Theorems.hex_44.hex_6e.Thm_GlobalTheory_ArcQ_Isolate_exists_sym
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.Isolate
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.ArcQ.Isolate
theorem _root_.solution (J : ℚ) : {ν : E | Freq ν ∧ Algebra.trace ℚ E ν = J}.Finite := by
  obtain ⟨D, hD, h⟩ := exists_den (E := E)
  have hfin := Embeddings.finite_of_norm_le E ℂ (D * (2 * J))
  refine Set.Finite.of_finite_image (f := fun ν => (D : E) * (2 * ν)) (hfin.subset ?_) ?_
  · rintro _ ⟨ν, ⟨⟨h1, h2, h3⟩, hJ⟩, rfl⟩
    refine ⟨h _ fun a => ?_, fun φ => ?_⟩
    · obtain ⟨t, ht, ht'⟩ := exists_sym a
      obtain ⟨m, hm⟩ := h3 t ht
      refine ⟨m, ?_⟩
      rw [← hm, ht' ν h1, mul_assoc, two_mul, map_add, two_mul]
    · have e1 : ‖φ ν‖ = (φ ν).re := by
        rw [← Complex.abs_re_eq_norm.mpr (im_zero h1 φ), abs_of_nonneg (h2 φ)]
      have e2 : (φ ν).re ≤ J := by
        rw [← hJ, trace_re]
        exact Finset.single_le_sum (f := fun τ : E →+* ℂ => (τ ν).re) (fun τ _ => h2 τ) (Finset.mem_univ φ)
      simp only [map_mul, map_natCast, map_ofNat, norm_mul, Complex.norm_natCast, Complex.norm_ofNat, e1]
      gcongr
  · intro x _ y _ hxy
    have hD' : (D : E) ≠ 0 := by exact_mod_cast hD.ne'
    simpa [hD'] using hxy
end GlobalTheory.ArcQ.Isolate

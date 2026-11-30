-- Prove2me | solution 1 for GlobalTheory.ArcQ.Isolate.exists_isolating
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:31:28.680156+00:00
-- url     : https://prove2.me/submissions/dba83cdf-66e6-4ab2-a082-567affa3ec7b

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e4.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_BetaPf
import Definitions.hex_bc.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IntEqOfWeightedSumEqWithSmallErrors
import Theorems.hex_e3.hex_3d.Thm_GlobalTheory_ArcQ_Isolate_trace_re
import Theorems.hex_29.hex_82.Thm_P2M_GlobalTheory_ArcQ_Isolate_cc_add__e427fd27f7cd
import Theorems.hex_b3.hex_cb.Thm_P2M_GlobalTheory_ArcQ_Isolate_cc_sub__4b2a6b28a353
import Theorems.hex_44.hex_64.Thm_GlobalTheory_ArcQ_Isolate_cc_nat
import Theorems.hex_99.hex_fe.Thm_GlobalTheory_ArcQ_Isolate_im_zero
import Theorems.hex_ca.hex_e4.Thm_GlobalTheory_ArcQ_Isolate_exists_sep
import Theorems.hex_b1.hex_cb.Thm_GlobalTheory_ArcQ_Isolate_slice_finite
import Theorems.hex_78.hex_4a.Thm_GlobalTheory_ArcQ_Isolate_int_eq_of_weighted_sum_eq_with_small_errors
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
theorem _root_.solution (ν₀ : E) (h₀ : Freq ν₀) : ∃ u : 𝓞 E, cc (u : E) = u ∧ (∀ τ : E →+* ℂ, 0 < (τ u).re) ∧
    ∀ ν, Freq ν → Algebra.trace ℚ E (ν * u) = Algebra.trace ℚ E (ν₀ * u) → ν = ν₀ := by
  classical
  have hfin := slice_finite (E := E) (Algebra.trace ℚ E ν₀)
  obtain ⟨t, ht, hsep⟩ := exists_sep ((hfin.toFinset.filter (· ≠ ν₀)).image (· - ν₀)) (by
    intro μ hμ
    obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp hμ
    rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hν
    exact ⟨sub_ne_zero.mpr hν.2, by rw [cc_sub', hν.1.1.1, h₀.1]⟩)
  set M : ℝ := ∑ τ : E →+* ℂ, |(τ t).re| with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hle : ∀ τ : E →+* ℂ, |(τ t).re| ≤ M := fun τ =>
    Finset.single_le_sum (f := fun τ : E →+* ℂ => |(τ t).re|) (fun _ _ => abs_nonneg _) (Finset.mem_univ τ)
  have hint : ∀ ν : E, Freq ν → ∃ i : ℤ, Algebra.trace ℚ E ν = i ∧ (0 : ℝ) ≤ i ∧
      |((Algebra.trace ℚ E (ν * t) : ℚ) : ℝ)| ≤ M * i := by
    intro ν hν
    obtain ⟨i, hi⟩ := hν.2.2 1 (by simpa using cc_nat (E := E) 1)
    have hi' : Algebra.trace ℚ E ν = i := by simpa using hi
    have hs : (i : ℝ) = ∑ τ : E →+* ℂ, (τ ν).re := by rw [← trace_re, hi']; simp
    refine ⟨i, hi', hs ▸ Finset.sum_nonneg fun τ _ => hν.2.1 τ, ?_⟩
    rw [trace_re, hs, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ => ?_)
    rw [map_mul, Complex.mul_re, im_zero hν.1, zero_mul, sub_zero, abs_mul, abs_of_nonneg (hν.2.1 τ), mul_comm]
    exact mul_le_mul_of_nonneg_right (hle τ) (hν.2.1 τ)
  obtain ⟨j, hj, hj0, hjb⟩ := hint ν₀ h₀
  obtain ⟨R, hR⟩ : ∃ R : ℕ, M * (2 * j + 1) < R := exists_nat_gt _
  have hu : (((R : 𝓞 E) + t : 𝓞 E) : E) = R + (t : E) := by simp
  have htr : ∀ ν : E, Algebra.trace ℚ E (ν * (R + (t : E))) = R * Algebra.trace ℚ E ν + Algebra.trace ℚ E (ν * t) := by
    intro ν
    rw [mul_add, map_add, mul_comm ν R, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  refine ⟨R + t, ?_, fun τ => ?_, fun ν hν h => ?_⟩
  · rw [hu, cc_add', cc_nat, ht]
  · rw [hu, map_add, map_natCast, Complex.add_re, Complex.natCast_re]
    have h1 := (abs_le.mp (hle τ)).1
    nlinarith [mul_nonneg hM0 hj0]
  · rw [hu, htr, htr] at h
    obtain ⟨i, hi, hi0, hib⟩ := hint ν hν
    have hij : i = j := by
      refine int_eq_of_weighted_sum_eq_with_small_errors M R _ _ i j hi0 hj0 hM0 hR hib hjb ?_
      rw [hi, hj] at h
      exact_mod_cast h
    by_contra hne
    have e : Algebra.trace ℚ E ν = Algebra.trace ℚ E ν₀ := by rw [hi, hj, hij]
    refine hsep (ν - ν₀) (Finset.mem_image_of_mem _ ?_) ?_
    · rw [Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨⟨hν, e⟩, hne⟩
    · rw [sub_mul, map_sub]; rw [e] at h; linarith
end GlobalTheory.ArcQ.Isolate

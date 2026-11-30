-- Prove2me | solution 1 for GlobalTheory.ArcQ.IsoTime.eq_zero_of_sum_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:45:36.583073+00:00
-- url     : https://prove2.me/submissions/922a4d52-6ad6-4105-b1cb-67f7be2d311f

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolArcNilpotent
import Definitions.hex_6b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RiemannFormFramePeriodsEqMajorant
import Definitions.hex_fe.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfSumSq
import Theorems.hex_d6.hex_1d.Thm_GlobalTheory_ArcQ_IsoTime_sum_cm
import Theorems.hex_f5.hex_75.Thm_GlobalTheory_ArcQ_IsoTime_exists_den
import Theorems.hex_dc.hex_a4.Thm_GlobalTheory_CMLattice_embAll_apply
import Theorems.hex_3a.hex_23.Thm_GlobalTheory_FramePeriod_cmType
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CMLattice.embAll_apply
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.IsoTime
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.ArcQ.IsoTime
theorem _root_.solution (X : Data E r) (d : X.Ψ → ℝ)
    (h : ∀ a : 𝓞 E, ∑ τ : X.Ψ, ‖τ.1 (a : E)‖ ^ 2 * d τ = 0) (τ : X.Ψ) : d τ = 0 := by
  classical
  have h1 : ∀ a : 𝓞 E, ∑ τ : X.Ψ, 2 * (τ.1 (a : E)).re * d τ = 0 := by
    intro a
    have e1 := h (a + 1)
    have e2 := h a
    have e3 := h 1
    have : ∑ τ : X.Ψ, 2 * (τ.1 (a : E)).re * d τ = ∑ τ : X.Ψ, ‖τ.1 ((a + 1 : 𝓞 E) : E)‖ ^ 2 * d τ -
        ∑ τ : X.Ψ, ‖τ.1 (a : E)‖ ^ 2 * d τ - ∑ τ : X.Ψ, ‖τ.1 ((1 : 𝓞 E) : E)‖ ^ 2 * d τ := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun τ _ => ?_
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      push_cast
      simp
      ring
    rw [this, e1, e2, e3]; ring
  let D : (E →+* ℂ) → ℂ := fun τ => if hτ : τ ∈ X.Ψ then (d ⟨τ, hτ⟩ : ℂ) else
    (d ⟨ComplexEmbedding.conjugate τ, by by_contra hc; exact hτ ((X.cmType τ).2 hc)⟩ : ℂ)
  have hinv : ∀ τ : E →+* ℂ, ComplexEmbedding.conjugate (ComplexEmbedding.conjugate τ) = τ := fun τ => by
    ext; simp
  have hD1 : ∀ τ : X.Ψ, D τ.1 = d τ := fun τ => by simp [D]
  have hD2 : ∀ τ : X.Ψ, D (ComplexEmbedding.conjugate τ.1) = d τ := fun τ => by
    simp only [D, dif_neg ((X.cmType τ.1).1 τ.2), hinv]
  have h2 : ∀ a : 𝓞 E, ∑ τ : E →+* ℂ, D τ * τ (a : E) = 0 := by
    intro a
    rw [sum_cm X]
    have := congrArg (fun t : ℝ => (t : ℂ)) (h1 a)
    simp only [Complex.ofReal_sum, Complex.ofReal_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hD1, hD2, ComplexEmbedding.conjugate_coe_eq, ← mul_add, Complex.add_conj]
    push_cast; ring
  have h3 : ∀ z : E, ∑ τ : E →+* ℂ, D τ * τ z = 0 := by
    intro z
    obtain ⟨m, hm, hi⟩ := exists_den z
    have := h2 ⟨m • z, hi⟩
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    refine (mul_eq_zero.1 ?_).resolve_left hm'
    rw [← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    change _ = D τ * τ (m • z)
    rw [map_zsmul, zsmul_eq_mul]; ring
  have hli : LinearIndependent ℂ (fun τ : E →+* ℂ => (τ : E → ℂ)) :=
    (linearIndependent_monoidHom E ℂ).comp (fun τ : E →+* ℂ => (τ : E →* ℂ)) RingHom.coe_monoidHom_injective
  have h4 := Fintype.linearIndependent_iff.1 hli D (by ext z; simpa using h3 z) τ.1
  rw [hD1] at h4
  exact_mod_cast h4
end GlobalTheory.ArcQ.IsoTime

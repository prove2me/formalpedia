-- Prove2me | solution 1 for GlobalTheory.ArcLie.cv_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:55:29.685245+00:00
-- url     : https://prove2.me/submissions/8efe9d06-6141-4331-bdf1-da4c59496bd1

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_9a.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DerivativeAlongTangentCombinationModuli
import Definitions.hex_33.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0OfIsPullback
import Definitions.hex_90.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameMatrixHasSum
import Theorems.hex_60.hex_7b.Thm_GlobalTheory_ArcLie_Cv_congr
import Theorems.hex_ad.hex_92.Thm_GlobalTheory_ArcLie_Cv_unique
import Theorems.hex_6c.hex_85.Thm_GlobalTheory_ArcLie_Cv_mul
import Theorems.hex_38.hex_9c.Thm_GlobalTheory_ArcLie_Cv_sum
import Theorems.hex_1c.hex_66.Thm_GlobalTheory_ArcLie_cv_of_mem
import Theorems.hex_79.hex_9e.Thm_GlobalTheory_ArcLie_cv_const
import Theorems.hex_27.hex_e2.Thm_GlobalTheory_ArcLie_Cv_mem
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_ArcTransport_GtRel_unique
import Theorems.hex_5d.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_unique
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_c8.hex_ee.Thm_GlobalTheory_HolHom_IsDerivAt_unique
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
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
noncomputable section
open GlobalTheory GlobalTheory.ArcLie
open Filter GlobalTheory.Conv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped LaurentSeries
variable {Ω : Type} (p : Ω → ℂ)
variable {p}
namespace GlobalTheory.ArcLie
theorem _root_.solution {F : Type} {m : ℕ} {A : F → Fin m → ℂ⸨X⸩} {B : F → ℂ⸨X⸩} {G : Fin m → ℂ⸨X⸩}
    {Aw : F → Fin m → Ω → ℂ} {Bw : F → Ω → ℂ} {Gw : Fin m → Ω → ℂ}
    (hB : ∀ f, B f = ∑ k, G k * A f k) (hsep : ∀ a : Fin m → ℂ⸨X⸩, (∀ f, ∑ k, a k * A f k = 0) → a = 0)
    (cA : ∀ f k, Cv p (A f k) (Aw f k)) (cB : ∀ f, Cv p (B f) (Bw f))
    (hw : ∀ f, ∀ᶠ ω in high p, Bw f ω = ∑ k, Gw k ω * Aw f k ω) (k : Fin m) : Cv p (G k) (Gw k) := by
  classical
  rcases eq_or_neBot (high p) with hb | hb
  · simp [Cv, hb]
  let A₀ : F → Fin m → convLaurent := fun f k => ⟨A f k, (cA f k).mem⟩
  have hspan : Submodule.span convLaurent (Set.range A₀) = ⊤ := by
    by_contra hne
    obtain ⟨L, hL, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    have h0 := hsep (fun k => (L (Pi.single k 1) : convLaurent)) fun f => by
      have h1 : L (A₀ f) = 0 := hle (Submodule.subset_span ⟨f, rfl⟩)
      rw [LinearMap.pi_apply_eq_sum_univ] at h1
      have h2 := congrArg (fun x : convLaurent => (x : ℂ⸨X⸩)) h1
      simp only [smul_eq_mul, IntermediateField.coe_sum, MulMemClass.coe_mul, ZeroMemClass.coe_zero, A₀] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_comm]
      congr 3
      ext j
      simp [Pi.single_apply, eq_comm]
    refine hL (LinearMap.pi_ext' fun k => LinearMap.ext_ring ?_)
    exact Subtype.ext (congrFun h0 k)
  obtain ⟨cf, hcf⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1
    (hspan.ge (Submodule.mem_top (x := (Pi.single k 1 : Fin m → convLaurent))))
  have hδ : ∀ j, ∑ f ∈ cf.support, (cf f : ℂ⸨X⸩) * A f j = algebraMap ℂ ℂ⸨X⸩ (if j = k then 1 else 0) := by
    intro j
    have h2 := congrArg (fun x : Fin m → convLaurent => convLaurent.val (x j)) hcf
    simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul] at h2
    refine h2.trans ?_
    by_cases hj : j = k <;> simp [hj]
  have hG : G k = ∑ f ∈ cf.support, (cf f : ℂ⸨X⸩) * B f := by
    simp only [hB, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_left_comm _ (G _), ← Finset.mul_sum, hδ]
    simp [apply_ite]
  have cc : ∀ f, Cv p (cf f) (fun ω => lsum (cf f) (eTwoPi (p ω))) := fun f => cv_of_mem (cf f).2
  have hδw : ∀ j, ∀ᶠ ω in high p, ∑ f ∈ cf.support, lsum (cf f) (eTwoPi (p ω)) * Aw f j ω = if j = k then 1 else 0 := by
    intro j
    have h1 := Cv.sum cf.support fun f _ => (cc f).mul (cA f j)
    rw [hδ] at h1
    exact h1.unique (cv_const _)
  rw [hG]
  refine (Cv.sum cf.support fun f _ => (cc f).mul (cB f)).congr ?_
  filter_upwards [eventually_all.2 hδw, (eventually_all_finset cf.support).2 fun f _ => hw f] with ω h1 h2
  rw [Finset.sum_congr rfl fun f hf => by rw [h2 f hf]]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm _ (Gw _ ω), ← Finset.mul_sum, h1]
  simp
end GlobalTheory.ArcLie

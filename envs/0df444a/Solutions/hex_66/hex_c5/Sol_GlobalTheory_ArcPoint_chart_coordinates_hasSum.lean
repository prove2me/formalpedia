-- Prove2me | solution 1 for GlobalTheory.ArcPoint.chart_coordinates_hasSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:26:33.329727+00:00
-- url     : https://prove2.me/submissions/9524fb01-66b6-40be-be89-97b830a27693

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_20.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ChartCoordinatesHasSum
import Theorems.hex_76.hex_1f.Thm_GlobalTheory_ArcPoint_eventually_upI
import Theorems.hex_05.hex_1e.Thm_GlobalTheory_ArcPoint_mem_sumRing_coe
import Theorems.hex_98.hex_c1.Thm_GlobalTheory_ArcPoint_eventually_of_isPullback
import Theorems.hex_56.hex_f3.Thm_GlobalTheory_ArcPoint_eventually_chart
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
namespace GlobalTheory.ArcPoint
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (σ : c.F →+* ℂ) [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ] (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (a : ArcIn Dw l β ℂ (σ.comp β)) (χ : Sp (PowerSeries ℂ) ⟶ Y.X) (W : Wit Y a χ) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (Fu : FamilyUnif Xo (σ.comp (IntermediateField.inclusion c.le).toRingHom) ty) (Ha : HolArc Y σ a χ W Fu) [Algebra c.F ℂ⸨X⸩] (p : TRing c.F) (j : Sp p.R ⟶ Xo.XF c) (φ : p.R →ₐ[c.F] ℂ⸨X⸩), (∀ x : c.F, algebraMap c.F ℂ⸨X⸩ x = HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C (R := ℂ) (σ x))) → χ ≫ Y.s = spMap (PowerSeries.C (R := ℂ)) ≫ spMap (σ.comp β) → Mono (spMap β) → IsOpenImmersion j → j ≫ pullback.snd _ _ = spMap (algebraMap c.F p.R) → spMap φ.toRingHom ≫ j ≫ Y.j = spMap (HahnSeries.ofPowerSeries ℤ ℂ) ≫ χ → ∃ T : ℝ, ∀ w : ℂ, T < w.im → ∃ ψ : p.R →ₐ[c.F] CAt σ, spMap ψ.toRingHom ≫ j ≫ pullback.fst _ _ = Fu.u Ha.i (Ha.Pw w) ∧ ∀ f : p.R, HasSum (fun m : ℤ => (φ f).coeff m * eTwoPi w ^ m) (toC (ψ f)) := by
  intro E _ _ _ H Dw l Xo c σ _ _ O _ β Y a χ W g ty Fu Ha _ p j φ hσ hχ _ hj hjs hφ
  have hex : ∀ w : ℂ, Ha.T < w.im → ∃ yF : Sp ℂ ⟶ Xo.XF c,
      yF ≫ pullback.fst _ _ = Fu.u Ha.i (Ha.Pw w) ∧ yF ≫ pullback.snd _ _ = spMap σ := by
    intro w hw
    refine ⟨pullback.lift (Fu.u Ha.i (Ha.Pw w)) (spMap σ) ?_, pullback.lift_fst _ _ _,
      pullback.lift_snd _ _ _⟩
    rw [Fu.over_σ _ _ (Ha.period w hw), ← Spec.map_comp]
    rfl
  have hex' : ∀ w : ℂ, ∃ yF : Sp ℂ ⟶ Xo.XF c, Ha.T < w.im →
      yF ≫ pullback.fst _ _ = Fu.u Ha.i (Ha.Pw w) ∧ yF ≫ pullback.snd _ _ = spMap σ := by
    intro w
    by_cases hw : Ha.T < w.im
    · obtain ⟨yF, h⟩ := hex w hw
      exact ⟨yF, fun _ => h⟩
    · obtain ⟨yF, -⟩ := hex (((Ha.T + 1 : ℝ) : ℂ) * Complex.I) (by simp)
      exact ⟨yF, fun h => absurd h hw⟩
  choose yF hyF using hex'
  have hyF' := GlobalTheory.ArcPoint.eventually_upI.2 ⟨Ha.T, hyF⟩
  haveI := Y.jQ_open
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (X := Y.X) (U := ⊤)
    (x := χ (IsLocalRing.closedPoint (PowerSeries ℂ))) trivial
  have hχU : ⊤ ≤ χ ⁻¹ᵁ U :=
    (Scheme.preimage_eq_top_of_closedPoint_mem (R := .of (PowerSeries ℂ)) χ hxU).ge
  have hpt : ∀ f : Γ(Y.X, U), ∀ᶠ w in GlobalTheory.ArcPoint.upI, ⊤ ≤ (yF w ≫ Y.j) ⁻¹ᵁ U ∧
      SumsAt (valR χ U f) w (valAt' (yF w ≫ Y.j) U f) := by
    intro f
    filter_upwards [hyF', GlobalTheory.ArcPoint.eventually_upI.2 (Ha.point U f hχU)] with w h1 h2
    exact h2 _ h1.1 h1.2
  have hk : (j ≫ Y.jQ) ≫ pullback.snd _ _ = spMap (algebraMap c.F p.R) := by
    rw [Category.assoc, Y.jQ_over, hjs]
  have hφσ : ∀ x, φ.toRingHom (algebraMap c.F p.R x) =
      HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C (σ x)) := fun x => (φ.commutes x).trans (hσ x)
  have hzt : ∀ᶠ w in GlobalTheory.ArcPoint.upI, (yF w ≫ Y.jQ) ≫ pullback.snd _ _ = spMap σ :=
    hyF'.mono fun w h => by rw [Category.assoc, Y.jQ_over, h.2]
  have hφ' : (spMap φ.toRingHom ≫ j ≫ Y.jQ) ≫ pullback.fst _ _ =
      spMap (HahnSeries.ofPowerSeries ℤ ℂ) ≫ χ := by
    rw [← hφ]
    simp only [Category.assoc, Model.j]
  have hz' : ∀ w, (yF w ≫ Y.jQ) ≫ pullback.fst _ _ = yF w ≫ Y.j := fun w => Category.assoc _ _ _
  obtain ⟨h1, h2⟩ := GlobalTheory.ArcPoint.eventually_of_isPullback (IsPullback.of_hasPullback Y.s (spMap β))
    (spMap φ.toRingHom ≫ j ≫ Y.jQ) (fun w => yF w ≫ Y.jQ) σ
    (φ.toRingHom.comp (algebraMap c.F p.R)) hφσ
    (by rw [Category.assoc, hk, ← Spec.map_comp]; rfl) hzt hU
    (by rw [hφ']; exact fun q _ => hχU (x := spMap _ q) trivial)
    ((hpt 0).mono fun w h => by rw [hz']; exact h.1)
    (fun f => (hpt f).mono fun w h => by
      rw [hφ', hz', GlobalTheory.Points.valR_spMap_comp _ _ _ hχU]
      exact GlobalTheory.ArcPoint.mem_sumRing_coe.2 h.2)
    (V := (j ≫ Y.jQ).opensRange) (fun q _ => ⟨spMap φ.toRingHom q, rfl⟩)
  have h3 := GlobalTheory.ArcPoint.eventually_chart (pullback.snd Y.s (spMap β)) (j ≫ Y.jQ) hk φ.toRingHom σ
    hφσ (fun w => yF w ≫ Y.jQ) hzt h1 h2
  refine GlobalTheory.ArcPoint.eventually_upI.1 ?_
  filter_upwards [h3, hyF'] with w ⟨ψ, e1, e2, e3⟩ h
  refine ⟨{ toRingHom := (show p.R →+* CAt σ from ψ), commutes' := e2 }, ?_, e3⟩
  have e4 : spMap ψ ≫ j = yF w := by
    rw [← cancel_mono Y.jQ, Category.assoc]
    exact e1
  have e5 : spMap ψ ≫ j ≫ pullback.fst _ _ = Fu.u Ha.i (Ha.Pw w) := by
    rw [← Category.assoc, e4, h.1]
  exact e5
end GlobalTheory.ArcPoint

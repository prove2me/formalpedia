-- Prove2me | solution 1 for GlobalTheory.PeriodTorus.exists_torusOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:41:14.679317+00:00
-- url     : https://prove2.me/submissions/ea359e82-8435-406f-a963-b55be32b914e

import Mathlib
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_55.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_IsOrth
import Definitions.hex_ba.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_TorusAtExistsOfParts
import Definitions.hex_68.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ConjEqNegOfSqEqNegNat
import Definitions.hex_2d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsTorusOfPeriodHermitian
import Theorems.hex_2a.hex_84.Thm_GlobalTheory_PeriodTorus_commute_of_im
import Theorems.hex_cf.hex_75.Thm_GlobalTheory_PeriodTorus_exists_root
import Theorems.hex_30.hex_24.Thm_GlobalTheory_PeriodTorus_exists_basis
import Theorems.hex_46.hex_a4.Thm_GlobalTheory_PeriodTorus_mult_add_mult_conj
import Theorems.hex_9a.hex_c2.Thm_GlobalTheory_PeriodTorus_coe_one_sub_w0
import Theorems.hex_94.hex_65.Thm_GlobalTheory_PeriodTorus_exists_idxEquiv
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_75.hex_48.Thm_GlobalTheory_ArcTransport_GtRel_torus
import Theorems.hex_d4.hex_5a.Thm_GlobalTheory_ArcTransport_IsTransport_torus
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
set_option autoImplicit false
open GlobalTheory GlobalTheory.PeriodTorus
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree GlobalTheory.EtaForm GlobalTheory.EtaAn GlobalTheory.ArcQ
attribute [local instance] Over.cartesianMonoidalCategory
open TorusAtAssembly
namespace GlobalTheory.PeriodTorus
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (Pm : D.La →+ (Fin g → ℂ)) (Hm : Matrix (Fin g) (Fin g) ℂ), IsTypeFn H D.p D.q ty → IsPeriod D ty Pm → Hm.IsHermitian → (∀ z : Fin g → ℂ, z ≠ 0 → 0 < (hermForm Hm z z).re) → (∀ a b, (hermForm Hm (Pm a) (Pm b)).im = D.EF a b) → ∃ (T : I2.PT E) (ψ : (Fin g → ℂ) ≃ₗ[ℂ] I2.Vsp T.dim), IsTorusOf D ty Pm Hm T ψ := by
  intro E _ _ _ H D g ty Pm Hm hty hP hH hpos hEF
  obtain ⟨hlin, -, hdisc, hspan, -⟩ := hP
  obtain ⟨e, he⟩ := exists_idxEquiv D hty
  obtain ⟨φ, hφ, hφc⟩ := exists_root Hm hH hpos
  obtain ⟨b₀, hb₀⟩ := exists_basis Pm hdisc hspan
  have hlin' (α : 𝓞 E) (a : D.La) : Pm (α • a) = fun k => ty k (α : E) * Pm a k := funext (hlin α a)
  have hcomm (α : 𝓞 E) : Commute Hm (Matrix.diagonal fun k => ty k (α : E)) := by
    refine commute_of_im Hm _ _ hspan ?_
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    have : (fun k => starRingEnd ℂ (ty k (α : E)) * Pm b k) = Pm (H.bar α • b) := by
      rw [hlin', H.bar_eq]
      simp only [IsCMField.complexEmbedding_complexConj]
    rw [this, ← hlin', hEF, hEF, D.adj]
  let ψ : (Fin g → ℂ) ≃ₗ[ℂ] I2.Vsp D.mult :=
    (φ.trans (LinearEquiv.funCongrLeft ℂ ℂ e)).trans (WithLp.linearEquiv 2 ℂ (I2.Idx D.mult → ℂ)).symm
  have hψ (z : Fin g → ℂ) (i : I2.Idx D.mult) : ψ z i = φ z (e i) := rfl
  have hform (z w : Fin g → ℂ) : I2.Hf (ψ z) (ψ w) = hermForm Hm z w := by
    rw [← hφ, I2.Hf]
    exact Fintype.sum_equiv e _ _ fun i => by rw [hψ, hψ]
  have hact (α : 𝓞 E) (z : Fin g → ℂ) : ψ (fun k => ty k (α : E) * z k) = I2.act α (ψ z) := by
    ext i
    rw [hψ, hφc _ (hcomm α)]
    change ty (e i) (α : E) * φ z (e i) = i.1 (α : E) * φ z (e i)
    rw [he]
  have hact' (α : 𝓞 E) (a : D.La) : I2.act α (ψ (Pm a)) = ψ (Pm (α • a)) := by rw [hlin', hact]
  have him (a b : D.La) : (I2.Hf (ψ (Pm a)) (ψ (Pm b))).im = D.EF a b := by rw [hform, hEF]
  have hcard : g = Fintype.card (I2.Idx D.mult) := by rw [Fintype.card_congr e, Fintype.card_fin]
  let Φ : (Fin g → ℂ) ≃ₗ[ℝ] I2.Vsp D.mult := ψ.restrictScalars ℝ
  let b : Module.Basis (Fin (2 * Fintype.card (I2.Idx D.mult))) ℝ (I2.Vsp D.mult) :=
    (b₀.map Φ).reindex (finCongr (by rw [← hcard]))
  have hlat : ∀ y, y ∈ I2.lat b ↔ ∃ a, ψ (Pm a) = y := by
    intro y
    have h1 : I2.lat b = (Submodule.span ℤ (Set.range b₀)).map
        ((Φ : (Fin g → ℂ) →ₗ[ℝ] I2.Vsp D.mult).restrictScalars ℤ) := by
      rw [Submodule.map_span, I2.lat, Module.Basis.range_reindex, ← Set.range_comp]
      rfl
    rw [h1, Submodule.mem_map]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨v, rfl⟩ := (hb₀ z).1 hz
      exact ⟨v, rfl⟩
    · rintro ⟨v, rfl⟩
      exact ⟨_, (hb₀ _).2 ⟨v, rfl⟩, rfl⟩
  have stable : ∀ (α : 𝓞 E) (y : I2.Vsp D.mult), y ∈ I2.lat b → I2.act α y ∈ I2.lat b := by
    intro α y hy
    obtain ⟨v, rfl⟩ := (hlat y).1 hy
    exact (hlat _).2 ⟨α • v, (hact' α v).symm⟩
  have par : ∀ y ∈ I2.lat b, ∀ z ∈ I2.lat b, ∃ k : ℤ,
      (I2.Hf y (I2.act H.w0 z)).im - (I2.Hf y (I2.act (1 - H.w0) z)).im - (I2.Hf y z).im = 2 * k := by
    intro y hy z hz
    obtain ⟨u, rfl⟩ := (hlat y).1 hy
    obtain ⟨v, rfl⟩ := (hlat z).1 hz
    refine ⟨D.EF u (H.w0 • v) - D.EF u v, ?_⟩
    rw [hact', hact', him, him, him, sub_smul, one_smul, map_sub]
    push_cast
    ring
  have perfect : ∀ χ : I2.lat b →+ ℤ, ∃ y ∈ I2.lat b, ∀ z : I2.lat b,
      (χ z : ℝ) = (I2.Hf y (z : I2.Vsp D.mult)).im := by
    intro χ
    let j : D.La →+ I2.lat b :=
      { toFun := fun v => ⟨ψ (Pm v), (hlat _).2 ⟨v, rfl⟩⟩
        map_zero' := by ext1; simp
        map_add' := fun u v => by ext1; simp }
    obtain ⟨u, hu⟩ := D.unimod.2 (χ.comp j).toIntLinearMap
    refine ⟨ψ (Pm u), (hlat _).2 ⟨u, rfl⟩, ?_⟩
    rintro ⟨z, hz⟩
    obtain ⟨v, rfl⟩ := (hlat z).1 hz
    rw [him, hu]
    rfl
  refine ⟨torus (D.p + D.q) (mult_add_mult_conj D) coe_one_sub_w0 stable par perfect, ψ, rfl, fun _ => rfl,
    hform, hlat, hact, fun a => ?_⟩
  change sgnFloor (I2.Hf (ψ (Pm a)) (I2.act H.w0 (ψ (Pm a)))).im = _
  rw [hact', him, sgnFloor, Int.floor_intCast]
end GlobalTheory.PeriodTorus

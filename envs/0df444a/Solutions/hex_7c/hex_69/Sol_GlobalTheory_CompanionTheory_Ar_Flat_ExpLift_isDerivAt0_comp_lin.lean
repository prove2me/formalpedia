-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ExpLift.isDerivAt0_comp_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:03:28.759843+00:00
-- url     : https://prove2.me/submissions/9e01232f-623d-40ef-b171-ba1943abfec5

import Mathlib
import Definitions.hex_89.hex_3d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExponentialFamilyPeriods
import Definitions.hex_20.hex_72.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeGram
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_2c.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLinearLiftOfAdditiveFamily
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExpLift
namespace GlobalTheory.CompanionTheory.Ar.Flat.ExpLift
theorem _root_.solution {g m : ℕ} {X : Scheme.{0}} (e : (Fin g → ℂ) → (Sp ℂ ⟶ X))
    (he : ∀ (U : X.Opens) (f : Γ(X, U)), ⊤ ≤ e 0 ⁻¹ᵁ U →
      DifferentiableAt ℂ (fun z => valAt' (e z) U f) 0)
    (L : (Fin m → ℂ) →ₗ[ℂ] (Fin g → ℂ)) (w : Fin m → ℂ) (v : Sp (DualNumber ℂ) ⟶ X) :
    IsDerivAt0 (fun z => e (L z)) w v ↔ IsDerivAt0 e (L w) v := by
  have hL0 : L 0 = 0 := map_zero L
  have hchain : ∀ (U : X.Opens) (_ : ⊤ ≤ v ⁻¹ᵁ U) (f : Γ(X, U)),
      spMap (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom ≫ v = e 0 →
      (fderiv ℂ (fun z => valAt' (e (L z)) U f) 0) w = (fderiv ℂ (fun z => valAt' (e z) U f) 0) (L w) := by
    intro U h f hv
    have hU : ⊤ ≤ e 0 ⁻¹ᵁ U := by
      rw [← hv]
      exact fun x _ => h (Set.mem_univ _)
    have hd' : DifferentiableAt ℂ (fun z => valAt' (e z) U f) ((LinearMap.toContinuousLinearMap L) 0) := by
      rw [map_zero]
      exact he U f hU
    have hLc : (fun z => valAt' (e (L z)) U f) =
        (fun z => valAt' (e z) U f) ∘ (LinearMap.toContinuousLinearMap L) := by
      funext z
      rfl
    rw [hLc, fderiv_comp 0 hd' (LinearMap.toContinuousLinearMap L).differentiableAt,
      ContinuousLinearMap.fderiv]
    simp only [ContinuousLinearMap.comp_apply, map_zero, LinearMap.coe_toContinuousLinearMap']
  constructor
  · rintro ⟨h1, h2⟩
    have hv : spMap (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom ≫ v = e 0 := h1.trans (congrArg e hL0)
    exact ⟨hv, fun U h f => (h2 U h f).trans (hchain U h f hv)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.trans (congrArg e hL0).symm, fun U h f => (h2 U h f).trans (hchain U h f h1).symm⟩
end GlobalTheory.CompanionTheory.Ar.Flat.ExpLift

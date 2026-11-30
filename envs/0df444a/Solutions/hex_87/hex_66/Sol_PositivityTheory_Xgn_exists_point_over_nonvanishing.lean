-- Prove2me | solution 1 for PositivityTheory.Xgn.exists_point_over_nonvanishing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:21:54.27547+00:00
-- url     : https://prove2.me/submissions/f187d30b-8c57-4d45-b778-6087da0e7b69

import Mathlib
import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_11.hex_e4.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsPointOverNonvanishing
import Theorems.hex_9d.hex_c4.Thm_PositivityTheory_Xgn_PointOverExistence_exists_algHom
import Theorems.hex_0a.hex_58.Thm_PositivityTheory_Xgn_PointOverExistence_scale
import Theorems.hex_4e.hex_23.Thm_P2M_PositivityTheory_Xgn_PointOverExistence_map_aeval__057849c42b3b
import Theorems.hex_ae.hex_1b.Thm_PositivityTheory_Xgn_PointOverExistence_evC_eq
import Theorems.hex_d5.hex_64.Thm_PositivityTheory_Xgn_PointOverExistence_aeval_ne_zero
import Theorems.hex_ba.hex_a9.Thm_PositivityTheory_Xgn_PointOverExistence_aeval_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 GlobalTheory.CompanionTheory.Ar.Flat
open PositivityTheory.Xgn.PointOverExistence
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] (F : Type) [Field F] [NumberField F] (y : (Σ k, ι k) → Ω) (φ : F →+* Ω) (σ : F →+* ℂ) (g : MRing ι) (d : K → ℕ), OverInt y φ → IsMultiHomog g d → g ∉ mCoordIdeal y → ∃ z, PtOver y φ σ z ∧ evC z g ≠ 0 := by
  intro K _ ι _ Ω _ F _ _ y φ σ g d hO hg hn
  choose c hc using hO.1
  letI : Algebra F Ω := φ.toAlgebra
  letI : Algebra F ℂ := σ.toAlgebra
  let t : K → Ω := fun k => (y ⟨k, c k⟩)⁻¹
  let w : (Σ k, ι k) → Ω := fun p => t p.1 * y p
  have hγ : aeval w g ≠ 0 := by
    rw [scale t y hg]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (inv_ne_zero (hc k)))
      (aeval_ne_zero hg hn)
  let A : Subalgebra F Ω := Algebra.adjoin F (insert (aeval w g)⁻¹ (Set.range w))
  haveI : Algebra.FiniteType F A :=
    Algebra.FiniteType.adjoin_of_finite ((Set.finite_range w).insert _)
  obtain ⟨ψ⟩ := exists_algHom F A
  let wA : (Σ k, ι k) → A := fun p => ⟨w p, Algebra.subset_adjoin (Or.inr ⟨p, rfl⟩)⟩
  let δ : A := ⟨(aeval w g)⁻¹, Algebra.subset_adjoin (Or.inl rfl)⟩
  have hco : ∀ f : MRing ι, ((aeval wA f : A) : Ω) = aeval w f := fun f =>
    map_aeval' (A.val : A →+* Ω) wA f
  have hev : ∀ f : MRing ι, evC (fun p => ψ (wA p)) f = ψ (aeval wA f) := fun f => by
    rw [evC_eq]
    exact (map_aeval' (ψ : A →+* ℂ) wA f).symm
  refine ⟨fun p => ψ (wA p), ⟨⟨fun k => ⟨c k, ?_⟩, fun f hf => ?_⟩, fun a e f h hf hh H => ?_⟩, ?_⟩
  · have : wA ⟨k, c k⟩ = 1 := Subtype.ext (inv_mul_cancel₀ (hc k))
    simp only [this, map_one]
    exact one_ne_zero
  · have : aeval wA f = 0 := Subtype.ext ((hco f).trans (aeval_eq_zero t hf))
    exact (hev f).trans (by rw [this, map_zero])
  · have : aeval wA f = algebraMap F A a * aeval wA h := by
      apply Subtype.ext
      rw [MulMemClass.coe_mul, hco, hco, scale t y hf, scale t y hh, H]
      show _ = φ a * _
      ring
    rw [hev, hev, this, map_mul, ψ.commutes]
    rfl
  · have : aeval wA g * δ = 1 := by
      apply Subtype.ext
      rw [MulMemClass.coe_mul, hco]
      exact mul_inv_cancel₀ hγ
    rw [hev]
    exact left_ne_zero_of_mul_eq_one (b := ψ δ) (by rw [← map_mul, this, map_one])
end PositivityTheory.Xgn

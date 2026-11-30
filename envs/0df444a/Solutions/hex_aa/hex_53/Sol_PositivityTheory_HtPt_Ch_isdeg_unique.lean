-- Prove2me | solution 1 for PositivityTheory.HtPt.Ch.isdeg_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:43:05.493445+00:00
-- url     : https://prove2.me/submissions/41d17f46-0a4e-4c44-baf3-9d0e576a5e35

import Mathlib
import Definitions.hex_ed.hex_d5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CurveSemiAbelianConjecture
import Definitions.hex_81.hex_15.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_SeparableFormGroupElementFixesUniquePositiveLine
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_f5.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitIffUnitAt
import Definitions.hex_ef.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtCompLocalHomStatement
import Definitions.hex_71.hex_5c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ChIsDeg
import Theorems.hex_66.hex_b7.Thm_PositivityTheory_HtPt_Ch_unitAt_div
import Theorems.hex_36.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_ValHom_exists_valAt_hom
import Theorems.hex_ad.hex_b5.Thm_GlobalTheory_T_valAt_comp_local_hom
import Theorems.hex_61.hex_3c.Thm_GroundTheory_FunctionField_Pic_deg_mk
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.FunctionField.Pic.deg_mk
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ch
namespace PositivityTheory.HtPt.Ch
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (K : Type) [Field K] (C : ACurve K) (z : Spec (CommRingCat.of K) ⟶ X) (Y : CurveIn C z) (Λ : Lat ξ Ω) (n n' : ℤ), IsCptGen ξ → Y.IsDeg Λ n → Y.IsDeg Λ n' → n = n' := by
  intro X Ω _ ξ K _ C z Y Λ n n' hξ ⟨h₀, h, s₀, s, r, g₀, g, hr, hf, e⟩
    ⟨h₀', h', s₀', s', r', g₀', g', hr', hf', e'⟩
  obtain ⟨φ, hφ, hu⟩ := ValHom.exists_valAt_hom X Ω ξ K z h₀ hξ
  have u₀ := unitAt_div g₀' g₀
  let c : K := φ ⟨s₀' / s₀, u₀.2.1⟩
  have hc : c ≠ 0 := ((hu ⟨_, u₀.2.1⟩).2 u₀).ne_zero
  have key : ∀ i, C.v i (r i) = C.v i (r' i) * C.v i c := by
    intro i
    obtain ⟨ψ, hψ, hv⟩ := ValHom.exists_valAt_hom X Ω ξ _ (Y.x i) (h i) hξ
    have u := unitAt_div (g i) (g' i)
    have hun : IsUnit (ψ ⟨_, u.2.1⟩) := (hv ⟨_, u.2.1⟩).2 u
    have hval := GlobalTheory.T.valAt_comp_local_hom X Ω ξ _ K (C.v i).valuationSubring.subtype (Y.x i) _ _
      ((hψ _ _).2 ⟨u.2.1, rfl⟩) (by rw [Y.gen i]; exact h₀)
    rw [Y.gen i] at hval
    obtain ⟨m1, e1⟩ := (hφ _ _).1 hval
    obtain ⟨m2, e2⟩ := (hφ _ _).1 (hr i).2
    obtain ⟨m3, e3⟩ := (hφ _ _).1 (hr' i).2
    have hone : C.v i ((C.v i).valuationSubring.subtype (ψ ⟨_, u.2.1⟩)) = 1 := by
      obtain ⟨w, hw⟩ := hun.exists_right_inv
      have h1 : C.v i ((ψ ⟨_, u.2.1⟩ : (C.v i).valuationSubring) : K) * C.v i (w : K) = 1 := by
        rw [← map_mul, ← MulMemClass.coe_mul, hw]; simp
      exact le_antisymm (ψ ⟨_, u.2.1⟩).2 (h1 ▸ mul_le_of_le_one_right' w.2)
    have : r i = (C.v i).valuationSubring.subtype (ψ ⟨_, u.2.1⟩) * (r' i * c) := by
      rw [← e1, ← e2, ← e3, ← map_mul, ← map_mul]
      congr 1
      refine Subtype.ext ?_
      have := (g' i).1
      have := g₀'.1
      have := g₀.1
      simp only [MulMemClass.coe_mul]
      field_simp
    rw [this, map_mul, hone, one_mul, map_mul]
  have h2 : ∀ i, (C.w i : ℤ) * WithZero.log (C.v i (r i)) =
      (C.w i : ℤ) * WithZero.log (C.v i (r' i)) + (C.w i : ℤ) * WithZero.log (C.v i c) := by
    intro i
    rw [key, WithZero.log_mul ((Valuation.ne_zero_iff _).2 (hr' i).1)
      ((Valuation.ne_zero_iff _).2 hc), mul_add]
  rw [e, e']
  simp only [h2]
  rw [finsum_add_distrib (hf'.subset fun i hi h1 => hi (by simp [h1]))
    ((C.fin c hc).subset fun i hi h1 => hi (by simp [h1])), C.prod c hc, add_zero]
end PositivityTheory.HtPt.Ch

-- Prove2me | solution 1 for GlobalTheory.lattice_unif_fibre_eq_of_period
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:57:55.401213+00:00
-- url     : https://prove2.me/submissions/dc444420-95d2-410c-80e8-a346dd5d515f

import Mathlib
import Definitions.hex_d0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HolomorphicUniformisationTangentUnimodularRiemanStatement
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_2e.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeUnifFibreEqOfPeriod
import Theorems.hex_d1.hex_92.Thm_GlobalTheory_IsVecOver_isTangent
import Theorems.hex_b5.hex_73.Thm_GlobalTheory_T_holomorphicUniformisation_tangent_unimodular_riemannForm
import Theorems.hex_8e.hex_36.Thm_GlobalTheory_existsUnique_isVecOver
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open scoped CategoryTheory.Obj UpperHalfPlane
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ThetaUnifAV → ∀ (R : Type) [CommRing R] (P : Out.PolAV (Sp R)) (v : epsR R ⟶ P.A) (s : R →+* ℂ) (L : PeriodPair) (c₀ ω : ℂ), P.g = 1 → IsTangent v → (∀ (P' : Out.PolAV (Sp ℂ)) (φ' : P'.A.left ⟶ P.A.left) (v' : epsR ℂ ⟶ P'.A) (u' : HolUnif P'.A P'.L P'.g) (w' : Fin P'.g → ℂ), IsPolFibre s P P' φ' → IsVecOver s φ' v v' → u'.IsDiff w' v' → w' ≠ 0 ∧ ∀ z : ℂ, z ∈ L.lattice ↔ z • w' ∈ u'.Λ) → c₀ ≠ 0 → (∀ z, z ∈ L.lattice ↔ ∃ m n : ℤ, z = c₀ * (m + n * ω)) → ∀ (P' : Out.PolAV (Sp ℂ)) (φ : P'.A.left ⟶ P.A.left), IsPolFibre s P P' φ → ∀ u : HolUnif P'.A P'.L P'.g, ∃ c : ℂ, c ≠ 0 ∧ ∀ z, z ∈ u.Λ ↔ ∃ m n : ℤ, z = fun _ => c * (m + n * ω) := by
  intro hU R _ P v s L c₀ ω hg hv H hc hL P' φ hφ u
  obtain ⟨v', hv', -⟩ := existsUnique_isVecOver hφ.2.1.1 v
  have htan : IsTangent v' := IsVecOver.isTangent hφ.2.1 hv' hv
  obtain ⟨w, hw, -⟩ := (GlobalTheory.T.holomorphicUniformisation_tangent_unimodular_riemannForm hU P' u).1 v' htan
  obtain ⟨hw0, hwL⟩ := H P' φ v' u w hφ hv' hw

  have hg' : P'.g = 1 := hφ.1.trans hg
  have i0 : Fin P'.g := ⟨0, by omega⟩
  have : Subsingleton (Fin P'.g) := by rw [hg']; infer_instance
  have hwi : w i0 ≠ 0 := by
    intro h
    apply hw0
    funext i
    rw [Subsingleton.elim i i0, h]
    rfl
  refine ⟨c₀ * w i0, mul_ne_zero hc hwi, fun z => ?_⟩
  obtain ⟨t, ht⟩ : ∃ t, t = z i0 / w i0 := ⟨_, rfl⟩
  have hz : z = t • w := by
    funext i
    rw [Subsingleton.elim i i0, Pi.smul_apply, smul_eq_mul, ht, div_mul_cancel₀ _ hwi]
  constructor
  · intro hzm
    rw [hz] at hzm
    obtain ⟨m, n, hmn⟩ := (hL t).1 ((hwL t).2 hzm)
    refine ⟨m, n, ?_⟩
    rw [hz]
    funext i
    rw [Subsingleton.elim i i0, Pi.smul_apply, smul_eq_mul, hmn]
    ring
  · rintro ⟨m, n, hmn⟩
    have hzi : z i0 = c₀ * w i0 * (m + n * ω) := congrFun hmn i0
    have htL : t ∈ L.lattice := by
      rw [hL]
      refine ⟨m, n, ?_⟩
      rw [ht, hzi]
      field_simp
    rw [hz]
    exact (hwL t).1 htL
end GlobalTheory

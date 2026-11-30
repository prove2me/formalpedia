-- Prove2me | solution 1 for LevelTowerAlt.nef_fibres_scaled_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:46:46.889177+00:00
-- url     : https://prove2.me/submissions/460833c8-d957-4e96-8c8a-8ba31a3ef2dc

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MetricsProjectionFormulaNef
import Definitions.hex_e5.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecializesOfUnits
import Definitions.hex_0e.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitSectionDivisorEq
import Definitions.hex_78.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PGeoNumCut
import Definitions.hex_40.hex_77.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_NefFibresScaledLattice
import Theorems.hex_23.hex_c6.Thm_LevelTowerAlt_N1_geoNum_one_add
import Theorems.hex_de.hex_ea.Thm_LevelTowerAlt_N1_geoNum_eq_zero
import Theorems.hex_73.hex_2b.Thm_GlobalTheory_CompanionTheory_Ar_Flat_IsUnitSec_symm
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ea.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_adjoin_eq
import Theorems.hex_ac.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_seg_ne
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TiePrimes
open LevelTowerAlt
open N1
namespace LevelTowerAlt
theorem _root_.solution : PB.Inputs → ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] [CharZero Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (ξ : Sp Ω ⟶ X) (L : Lat ξ Ω) (a a' : K → ℤ) (e e' u : Ω), CoordTie ℤ ξ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩) → u ≠ 0 → L.IsDegOn Set.univ y a e → (L.scale u).IsDegOn Set.univ y a' e' → NefOnFibres (mCoordIdeal y) a → NefOnFibres (mCoordIdeal y) a' := by
  intro _ X Ω _ _ K _ J _ y ξ L a a' e e' u tie hu h h' hnef W hW hP hch hdim
  have hl : u * e / e' ≠ 0 := div_ne_zero (mul_ne_zero hu h.1) h'.1
  have h0 := geoNum_eq_zero y (u * e / e') hl (a' - a) (fun c hc => ?_) W hW hP hch hdim
  · have e2 : a' = a + (a' - a) := by abel
    rw [e2, geoNum_one_add, h0, add_zero]
    exact hnef W hW hP hch hdim
  have key : ∀ p : Cpt ξ, InChart ξ (seg y) c p →
      u * e / e' * ∏ k, y ⟨k, c k⟩ ^ (-(a' - a) k) ∈ regAt ξ p ∧
        (u * e / e' * ∏ k, y ⟨k, c k⟩ ^ (-(a' - a) k))⁻¹ ∈ regAt ξ p := by
    intro p hp
    have e1 := h.2 p trivial c hp
    have e2 := h'.2 p trivial c hp
    have e3 : Submodule.span (regAt ξ p) {u * ((∏ k, y ⟨k, c k⟩ ^ a k) * e)} =
        Submodule.span (regAt ξ p) {(∏ k, y ⟨k, c k⟩ ^ a' k) * e'} := by
      rw [← smul_eq_mul (∏ k, y ⟨k, c k⟩ ^ a' k), ← e2, Lat.scale, Lat.map, e1, Submodule.map_span, Set.image_singleton]
      rfl
    have n1 : ∏ k, y ⟨k, c k⟩ ^ a k ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (hc k)
    have n2 : ∏ k, y ⟨k, c k⟩ ^ a' k ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (hc k)
    have e4 : ∏ k, y ⟨k, c k⟩ ^ (-(a' - a) k) = (∏ k, y ⟨k, c k⟩ ^ a k) / ∏ k, y ⟨k, c k⟩ ^ a' k := by
      rw [← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun k _ => by rw [← zpow_sub₀ (hc k)]; simp
    have he := h.1
    have he' := h'.1
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (e3 ▸ Submodule.mem_span_singleton_self _ :
      u * ((∏ k, y ⟨k, c k⟩ ^ a k) * e) ∈ Submodule.span (regAt ξ p) {(∏ k, y ⟨k, c k⟩ ^ a' k) * e'})
    obtain ⟨r', hr'⟩ := Submodule.mem_span_singleton.1 (e3.symm ▸ Submodule.mem_span_singleton_self _ :
      (∏ k, y ⟨k, c k⟩ ^ a' k) * e' ∈ Submodule.span (regAt ξ p) {u * ((∏ k, y ⟨k, c k⟩ ^ a k) * e)})
    replace hr : (r : Ω) * ((∏ k, y ⟨k, c k⟩ ^ a' k) * e') = u * ((∏ k, y ⟨k, c k⟩ ^ a k) * e) := hr
    replace hr' : (r' : Ω) * (u * ((∏ k, y ⟨k, c k⟩ ^ a k) * e)) = (∏ k, y ⟨k, c k⟩ ^ a' k) * e' := hr'
    rw [e4]
    constructor
    · convert r.2 using 1
      field_simp
      linear_combination -hr
    · convert r'.2 using 1
      field_simp
      linear_combination -hr'
  rw [← adjoin_eq hc]
  exact ⟨(tie.ring c (seg_ne hc) _).2 fun p hp => (key p hp).1, (tie.ring c (seg_ne hc) _).2 fun p hp => (key p hp).2⟩
end LevelTowerAlt

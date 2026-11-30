-- Prove2me | solution 1 for GlobalTheory.VerticalUnit.exists_basicOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:13:28.193123+00:00
-- url     : https://prove2.me/submissions/cf6fe238-6d76-453c-b713-cec184b95003

import Mathlib
import Definitions.hex_8b.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TransSec
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUniqueLbIsoPullEqOfCoheightLeOne
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingStalkGeneric
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_66.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoStalkMapOfFlatOfSurjectiveOnStalks
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_2f.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstMulEqUnit
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.VerticalUnit
namespace GlobalTheory.VerticalUnit
theorem _root_.solution {R : Type} [CommRing R] [IsDedekindDomain R] {X : Scheme.{0}} [NoetherianSpace X]
    (q : X ⟶ Sp R) (v : Sp R) (S : Set X) (hS : IsOpen S) (h0 : ∀ x, (q x).asIdeal = ⊥ → x ∈ S)
    (hv : v.asIdeal ≠ ⊥ → ∃ ξ ∈ S, Order.coheight ξ = 1 ∧ ∀ x, q x = v → ξ ⤳ x) :
    ∃ f : R, f ∉ v.asIdeal ∧ ∀ x, f ∉ (q x).asIdeal → Order.coheight x = 1 → x ∈ S := by
  classical
  obtain ⟨T, hT, hc, hi, hU⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hS.isClosed_compl
  have key : ∀ Z : T, ∃ f : R, f ∉ v.asIdeal ∧ ∀ x ∈ Z.1, f ∉ (q x).asIdeal → q x = v ∧ v.asIdeal ≠ ⊥ := by
    rintro ⟨Z, hZ⟩
    have hg := (hi Z hZ).isGenericPoint_genericPoint (hc Z hZ)
    set z := (hi Z hZ).genericPoint
    have hz : (q z).asIdeal ≠ ⊥ := fun h => (hU.ge (Set.subset_sUnion_of_mem hZ hg.mem)) (h0 z h)
    have hm : (q z).asIdeal.IsMaximal := (q z).2.isMaximal hz
    have hx : ∀ x ∈ Z, q x = q z := fun x hx => PrimeSpectrum.ext (hm.eq_of_le (q x).2.ne_top
      ((PrimeSpectrum.le_iff_specializes _ _).2 ((hg.specializes hx).map q.continuous))).symm
    by_cases h : q z = v
    · exact ⟨1, (Ideal.ne_top_iff_one _).1 v.2.ne_top, fun x hx' _ => ⟨(hx x hx').trans h, h ▸ hz⟩⟩
    · obtain ⟨f, hf, hf'⟩ := SetLike.not_le_iff_exists.1 fun hle : (q z).asIdeal ≤ v.asIdeal =>
        h (PrimeSpectrum.ext (hm.eq_of_le v.2.ne_top hle))
      exact ⟨f, hf', fun x hx' hn => (hn (by rw [hx x hx']; exact hf)).elim⟩
  choose f hf hf' using key
  have := hT.fintype
  refine ⟨∏ Z, f Z, v.asIdeal.primeCompl.prod_mem fun Z _ => hf Z, fun x hx h1 => ?_⟩
  by_contra hxS
  obtain ⟨Z, hZ, hxZ⟩ := hU.le hxS
  obtain ⟨e, hne⟩ := hf' ⟨Z, hZ⟩ x hxZ fun h =>
    hx (Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem f (Finset.mem_univ _)) h)
  obtain ⟨ξ, hξ, h1', hs⟩ := hv hne
  have hlt : x < ξ := lt_of_le_not_ge (hs x e) fun h' =>
    hxS ((show x ⤳ ξ from h').mem_open hS hξ)
  have := Order.coheight_add_one_le hlt
  rw [h1, h1'] at this
  exact absurd this (by decide)
end GlobalTheory.VerticalUnit

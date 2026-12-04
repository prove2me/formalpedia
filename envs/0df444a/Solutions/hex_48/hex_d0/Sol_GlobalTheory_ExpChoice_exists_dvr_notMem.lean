-- Prove2me | solution 1 for GlobalTheory.ExpChoice.exists_dvr_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:27:29.725888+00:00
-- url     : https://prove2.me/submissions/5e18035d-6fb8-4cc5-b2ea-854f8aa564ed

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_2b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BijectiveAlgebraMapIntegralClosureOfBirational
import Definitions.hex_15.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowerSectionSpecialFibre
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1b.hex_f6.Thm_GlobalTheory_Cartier_unitAt_fnOf_iff
import Theorems.hex_9f.hex_22.Thm_GlobalTheory_isIntegrallyClosed_sections_of_stalks
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
open GlobalTheory GlobalTheory.ExpChoice
variable {X : Scheme.{0}} [IsIntegral X]
namespace GlobalTheory.ExpChoice
theorem _root_.solution [IsLocallyNoetherian X]
    (hN : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (π : Γ(X, ⊤))
    (hπ : genericPoint X ∈ X.basicOpen π) {z₀ : X} (hz₀ : z₀ ∉ X.basicOpen π) :
    ∃ z : X, z ∉ X.basicOpen π ∧ IsDiscreteValuationRing (X.presheaf.stalk z) := by
  have hπ0 : fnOf ⊤ trivial π ≠ 0 :=
    ((unitAt_fnOf_iff (show genericPoint X ∈ (⊤ : X.Opens) from trivial) trivial π).2 hπ).ne_zero
  obtain ⟨U, hU, hz₀U, -⟩ := exists_isAffineOpen_mem_and_subset (x := z₀) (U := ⊤) trivial
  haveI : Nonempty U := ⟨⟨z₀, hz₀U⟩⟩
  have hg : genericPoint X ∈ U := gen_mem hz₀U
  haveI : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  haveI : IsIntegrallyClosed Γ(X, U) := GlobalTheory.isIntegrallyClosed_sections_of_stalks hN hU
  let a : Γ(X, U) := ReciprocityTheory.ChartRestriction.G.Geo.Tor.resG X (le_top : U ≤ ⊤) π
  have ha : a ≠ 0 := by
    intro h0
    apply hπ0
    rw [← fnOf_resG (le_top : U ≤ ⊤) hg π]
    exact (congrArg (fnOf U hg) h0).trans (map_zero _)
  have hba : X.basicOpen a = U ⊓ X.basicOpen π := X.basicOpen_res π (homOfLE (le_top : U ≤ ⊤)).op
  have haq : a ∈ (hU.primeIdealOf ⟨z₀, hz₀U⟩).asIdeal := by
    have hz' : hU.fromSpec (hU.primeIdealOf ⟨z₀, hz₀U⟩) ∉ X.basicOpen a := by
      rw [hU.fromSpec_primeIdealOf ⟨z₀, hz₀U⟩, hba]
      exact fun h => hz₀ h.2
    have := mt (fun h => (hU.fromSpec_preimage_basicOpen a).ge h) hz'
    by_contra h
    exact this ((PrimeSpectrum.mem_basicOpen _ _).2 h)
  obtain ⟨p, hp, -⟩ := Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem _).2 haq)
  haveI : p.IsPrime := hp.1.1
  have hap : a ∈ p := (Ideal.span_singleton_le_iff_mem _).1 hp.1.2
  have h1 : p.height = 1 := by
    refine le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ p hp) ?_
    rw [ENat.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
    rintro rfl
    exact ha hap
  let P : PrimeSpectrum Γ(X, U) := ⟨p, inferInstance⟩
  have hz : hU.fromSpec P ∈ U := hU.range_fromSpec.le ⟨P, rfl⟩
  letI : Algebra Γ(X, U) (X.presheaf.stalk (hU.fromSpec P)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨_, hz⟩
  haveI : IsLocalization.AtPrime (X.presheaf.stalk (hU.fromSpec P)) p := hU.isLocalization_stalk' P hz
  refine ⟨hU.fromSpec P, fun h => ?_, GlobalTheory.isDiscreteValuationRing_of_height_eq_one p h1 _⟩
  have h2 : hU.fromSpec P ∈ X.basicOpen a := by rw [hba]; exact ⟨hz, h⟩
  have h3 := (hU.fromSpec_preimage_basicOpen a).le h2
  exact (PrimeSpectrum.mem_basicOpen _ _).1 h3 hap
end GlobalTheory.ExpChoice

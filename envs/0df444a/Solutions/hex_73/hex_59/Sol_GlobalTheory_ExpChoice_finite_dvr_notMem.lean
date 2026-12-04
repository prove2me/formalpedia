-- Prove2me | solution 1 for GlobalTheory.ExpChoice.finite_dvr_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:27:35.214682+00:00
-- url     : https://prove2.me/submissions/3eb0727e-8da3-457f-9b5e-7b0481b0f6e2

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_2b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BijectiveAlgebraMapIntegralClosureOfBirational
import Definitions.hex_15.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowerSectionSpecialFibre
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1b.hex_f6.Thm_GlobalTheory_Cartier_unitAt_fnOf_iff
import Theorems.hex_2c.hex_cb.Thm_GlobalTheory_finite_height_eq_one_mem
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
open GlobalTheory GlobalTheory.ExpChoice
variable {X : Scheme.{0}} [IsIntegral X]
namespace GlobalTheory.ExpChoice
theorem _root_.solution [IsLocallyNoetherian X] [CompactSpace X] (π : Γ(X, ⊤))
    (hπ : genericPoint X ∈ X.basicOpen π) :
    {z : X | z ∉ X.basicOpen π ∧ IsDiscreteValuationRing (X.presheaf.stalk z)}.Finite := by
  have hπ0 : fnOf ⊤ trivial π ≠ 0 :=
    ((unitAt_fnOf_iff (show genericPoint X ∈ (⊤ : X.Opens) from trivial) trivial π).2 hπ).ne_zero
  have hcov : (Set.univ : Set X) ⊆ ⋃ U : X.affineOpens, ((U : X.Opens) : Set X) := fun x _ => by
    obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
    exact Set.mem_iUnion.2 ⟨⟨U, hU⟩, hx⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun U : X.affineOpens => ((U : X.Opens) : Set X)) (fun U => (U : X.Opens).isOpen) hcov
  have fin : ∀ U : X.affineOpens,
      ({z : X | z ∉ X.basicOpen π ∧ IsDiscreteValuationRing (X.presheaf.stalk z)} ∩
        ((U : X.Opens) : Set X)).Finite := by
    rintro ⟨U, hU⟩
    by_cases hne : Nonempty U
    swap
    · refine Set.finite_empty.subset fun z hz => hne ⟨⟨z, hz.2⟩⟩
    have hg : genericPoint X ∈ U := by
      obtain ⟨⟨x, hx⟩⟩ := hne
      exact gen_mem hx
    haveI : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    let a : Γ(X, U) := ReciprocityTheory.ChartRestriction.G.Geo.Tor.resG X (le_top : U ≤ ⊤) π
    have ha : a ≠ 0 := by
      intro h0
      apply hπ0
      rw [← fnOf_resG (le_top : U ≤ ⊤) hg π]
      exact (congrArg (fnOf U hg) h0).trans (map_zero _)
    have hba : X.basicOpen a = U ⊓ X.basicOpen π := X.basicOpen_res π (homOfLE (le_top : U ≤ ⊤)).op
    refine ((GlobalTheory.finite_height_eq_one_mem ha).image hU.fromSpec).subset ?_
    rintro z ⟨⟨hzπ, hdvr⟩, hzU⟩
    refine ⟨hU.primeIdealOf ⟨z, hzU⟩, ⟨?_, ?_⟩, hU.fromSpec_primeIdealOf ⟨z, hzU⟩⟩
    · let y : U := ⟨z, hzU⟩
      haveI : IsDiscreteValuationRing (X.presheaf.stalk (y : X)) := hdvr
      letI : Algebra Γ(X, U) (X.presheaf.stalk (y : X)) := X.presheaf.algebra_section_stalk y
      haveI := hU.isLocalization_stalk y
      have e := IsLocalization.AtPrime.ringKrullDim_eq_height (hU.primeIdealOf y).asIdeal
        (X.presheaf.stalk (y : X))
      rw [IsDiscreteValuationRing.ringKrullDim_eq_one] at e
      exact_mod_cast e.symm
    · have hz' : hU.fromSpec (hU.primeIdealOf ⟨z, hzU⟩) ∉ X.basicOpen a := by
        rw [hU.fromSpec_primeIdealOf ⟨z, hzU⟩, hba]
        exact fun h => hzπ h.2
      have := mt (fun h => (hU.fromSpec_preimage_basicOpen a).ge h) hz'
      by_contra h
      exact this ((PrimeSpectrum.mem_basicOpen _ _).2 h)
  refine (t.finite_toSet.biUnion fun U _ => fin U).subset fun z hz => ?_
  obtain ⟨U, hU, hzU⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ z))
  exact Set.mem_biUnion hU ⟨hz, hzU⟩
end GlobalTheory.ExpChoice

-- Prove2me | solution 1 for P2M_GlobalTheory_Amb_isIntegral_of_polyCovered__d93e4d2c14c2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:47:02.379712+00:00
-- url     : https://prove2.me/submissions/02b5e175-a1ee-4637-833e-9314cc115b16

import Mathlib
import Definitions.hex_9b.hex_10.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_PolyDef
import Definitions.hex_93.hex_4a.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_PolyCons
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Amb
variable {k : Type} [CommRing k]
namespace GlobalTheory.Amb
theorem _root_.solution [IsDomain k] {X : Scheme.{0}} (f : X ⟶ Sp k) (d : ℕ) (h : PolyCovered f d) :
    IsIntegral X := by
  obtain ⟨ξ, -, hcov⟩ := h
  haveI : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := by
    intro x
    obtain ⟨σ, _, e, he, -, -, ⟨y, rfl⟩, -⟩ := hcov x
    haveI := he
    exact isReduced_of_injective (e.stalkMap y).hom
      (asIso (e.stalkMap y)).commRingCatIsoToRingEquiv.injective
  haveI : IsReduced X := isReduced_of_isReduced_stalk X
  have hirr : ∀ x : X, ∃ R : Set X, IsOpen R ∧ IsIrreducible R ∧ x ∈ R ∧ ξ ∈ R := by
    intro x
    obtain ⟨σ, _, e, he, -, -, hx, hξ⟩ := hcov x
    haveI := he
    refine ⟨Set.range e, e.isOpenEmbedding.isOpen_range, ?_, hx, hξ⟩
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ (Sp (MvPolynomial σ k))).image _
      e.continuous.continuousOn
  haveI : IrreducibleSpace X := by
    refine (irreducibleSpace_def X).mpr ⟨⟨ξ, trivial⟩, ?_⟩
    rintro u v hu hv ⟨a, -, ha⟩ ⟨b, -, hb⟩
    obtain ⟨Ra, hRa, iRa, haRa, hξa⟩ := hirr a
    obtain ⟨Rb, hRb, iRb, hbRb, hξb⟩ := hirr b
    obtain ⟨p, hpa, hpu, hpb⟩ := iRa.2 u Rb hu hRb ⟨a, haRa, ha⟩ ⟨ξ, hξa, hξb⟩
    obtain ⟨q, -, ⟨hqu, -⟩, hqv⟩ :=
      iRb.2 (u ∩ Ra) v (hu.inter hRa) hv ⟨p, hpb, hpu, hpa⟩ ⟨b, hbRb, hb⟩
    exact ⟨q, trivial, hqu, hqv⟩
  exact isIntegral_of_irreducibleSpace_of_isReduced X
end GlobalTheory.Amb

-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.CptIn.Intr.ratMap_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:34:25.490162+00:00
-- url     : https://prove2.me/submissions/7d36f1b1-056e-43be-b4c8-f576d446eed8

import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPullWedge
import Definitions.hex_c9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemOfAevalEqZero
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_0a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdUpdateDiv
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_fc.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFormNotInCoordIdeal
import Theorems.hex_0f.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CptIn_Intr_ratMap_coe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.CptIn GlobalTheory.CompanionTheory.Ar.Flat.CptIn.Intr
open GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
namespace GlobalTheory.CompanionTheory.Ar.Flat.CptIn.Intr
theorem _root_.solution {Ω : Type} [Field Ω] (y : (Σ k, J k) → Ω) (c : ∀ k, J k) :
    Function.Surjective (ratMap y c) := by
  rintro ⟨r, hr⟩
  have h : r ∈ (aeval (fun p : Σ k, J k => y p / y ⟨p.1, c p.1⟩) : MRing J →ₐ[ℤ] Ω).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact hr
  obtain ⟨g, rfl⟩ := h
  exact ⟨g, Subtype.ext (ratMap_coe y c g)⟩
end GlobalTheory.CompanionTheory.Ar.Flat.CptIn.Intr

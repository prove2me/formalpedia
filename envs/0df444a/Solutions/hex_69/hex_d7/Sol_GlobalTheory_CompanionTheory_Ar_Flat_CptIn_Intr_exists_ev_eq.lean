-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.CptIn.Intr.exists_ev_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:52:45.641563+00:00
-- url     : https://prove2.me/submissions/e22f00bc-64e9-41e5-9e29-0c365f3dfeae

import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPullWedge
import Definitions.hex_c9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemOfAevalEqZero
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_0a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdUpdateDiv
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_fc.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFormNotInCoordIdeal
import Theorems.hex_fd.hex_98.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CptIn_Intr_genMap_germ
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.CptIn GlobalTheory.CompanionTheory.Ar.Flat.CptIn.Intr
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.Flat.CptIn.Intr
theorem _root_.solution {ξ : Spec (CommRingCat.of Ω) ⟶ X} {U : X.Opens} (hU : IsAffineOpen U) (h : genPt ξ ∈ U)
    (sp : ∀ q : X, q ∈ U → genPt ξ ⤳ q) (a : Ω) (ha : ∀ q : Cpt ξ, q.1 ∈ U → a ∈ regAt ξ q) :
    ∃ s, ev ξ U h s = a := by
  let I : Ideal Γ(X, U) :=
    { carrier := {s | ∃ r, a * ev ξ U h s = ev ξ U h r}
      add_mem' := by
        rintro s t ⟨r, hr⟩ ⟨r', hr'⟩
        exact ⟨r + r', by rw [map_add, map_add, mul_add, hr, hr']⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro t s ⟨r, hr⟩
        exact ⟨t * r, by rw [smul_eq_mul, map_mul, map_mul, ← hr]; ring⟩ }
  by_cases hd : I = ⊤
  · obtain ⟨r, hr⟩ : (1 : Γ(X, U)) ∈ I := hd ▸ Submodule.mem_top
    exact ⟨r, by simpa using hr.symm⟩
  · exfalso
    obtain ⟨P, hP, hIP⟩ := Ideal.exists_le_maximal I hd
    let y : PrimeSpectrum Γ(X, U) := ⟨P, hP.isPrime⟩
    have hy : hU.fromSpec y ∈ U := by
      have : hU.fromSpec y ∈ Set.range hU.fromSpec := ⟨y, rfl⟩
      rwa [hU.range_fromSpec] at this
    let q : Cpt ξ := ⟨hU.fromSpec y, sp _ hy⟩
    letI := X.presheaf.algebra_section_stalk (⟨hU.fromSpec y, hy⟩ : U)
    haveI : IsLocalization.AtPrime (X.presheaf.stalk (hU.fromSpec y)) y.asIdeal := hU.isLocalization_stalk' y hy
    obtain ⟨t, ht⟩ := ha q hy
    obtain ⟨⟨r, s⟩, e⟩ := IsLocalization.surj y.asIdeal.primeCompl t
    refine s.2 (hIP ⟨r, ?_⟩)
    rw [← genMap_germ h q hy, ← genMap_germ h q hy, ← ht, ← map_mul]
    exact congrArg _ e
end GlobalTheory.CompanionTheory.Ar.Flat.CptIn.Intr

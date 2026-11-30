-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.PreFamExt.test_bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:53:00.532445+00:00
-- url     : https://prove2.me/submissions/43a37997-2355-4af7-9143-c94565989352

import Mathlib
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_42.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeBaseChangeLargerRingHoldsStatement
import Definitions.hex_98.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerLiftOfEmbedding
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_90.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelDescentGenericFibre
import Theorems.hex_e6.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_Num_PreFamExt_facts_of_restrict
import Theorems.hex_02.hex_44.Thm_GlobalTheory_CompanionTheory_Ar_Num_PreFamExt_bc_bc
import Theorems.hex_67.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_Num_PreFamExt_not_unit_of_mem_maximalIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PreFamExt
open GlobalTheory.CompanionTheory.Ar.Num.LocFreeBC
variable {O O' Ω Ω' : Type} [CommRing O] [CommRing O'] [Field Ω] [Field Ω'] [Algebra O O'] [Algebra O Ω]
  [Algebra Ω Ω'] [Algebra O' Ω'] [Algebra O Ω'] [IsScalarTower O O' Ω'] [IsScalarTower O Ω Ω']
  {F : Type} [Field F] [Fintype F] {n : ℕ} {Sg : Type} {r s : Sg → ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Num.PreFamExt
theorem _root_.solution [IsLocalRing O] [IsDomain O'] [IsDiscreteValuationRing O'] [IsLocalHom (algebraMap O O')]
    (D : LieLatticeData Ω F n Sg r s) (R : Subalgebra O Ω) (R' : Subalgebra O' Ω')
    (hR : ∀ a ∈ R, algebraMap Ω Ω' a ∈ R') {p : ℕ} (hp0' : (p : O') ≠ 0) (hpn' : ¬ IsUnit (p : O'))
    (σ : Sg → F →+* IsLocalRing.ResidueField O) (χ₀ : Sg → F →*₀ O')
    (hχ₀ : ∀ τ a, IsLocalRing.residue O' (χ₀ τ a) =
      ((IsLocalRing.ResidueField.map (algebraMap O O')).comp (σ τ)) a) (φ : Equiv.Perm Sg) (w : O)
    (H : ∀ (C : Type) [Field C] [Algebra O C] [Algebra Ω C] [IsScalarTower O Ω C]
      (RC : Subalgebra O C), IsTestPt p R RC → ∀ χ : Sg → F →*₀ C,
      (∀ τ a (o : O), IsLocalRing.residue O o = σ τ a →
        χ τ a - algebraMap O C o ∈ RC ∧ ∀ u ∈ RC, u * (χ τ a - algebraMap O C o) ≠ 1) →
      (D.bc RC).Facts RC p (algebraMap O C w) (fun τ a => χ τ a) φ) :
    (D.bc (R'.restrictScalars O)).TestFacts R' p (algebraMap O' Ω' (algebraMap O O' w))
      (fun τ a => algebraMap O' Ω' (χ₀ τ a)) φ := by
  intro C _ _ _ _ RC hT
  obtain ⟨hcl, ⟨v, hv, hvp⟩, hadic, hmap⟩ := hT
  letI aOC : Algebra O C := ((algebraMap O' C).comp (algebraMap O O')).toAlgebra
  letI aΩC : Algebra Ω C := ((algebraMap Ω' C).comp (algebraMap Ω Ω')).toAlgebra
  haveI t1 : IsScalarTower O O' C := IsScalarTower.of_algebraMap_eq' rfl
  haveI t2 : IsScalarTower Ω Ω' C := IsScalarTower.of_algebraMap_eq' rfl
  have hOC : ∀ o : O, algebraMap O C o = algebraMap Ω' C (algebraMap O' Ω' (algebraMap O O' o)) := fun o => by
    rw [← IsScalarTower.algebraMap_apply O' Ω' C]; rfl
  haveI t3 : IsScalarTower O Ω C := IsScalarTower.of_algebraMap_eq fun o => by
    rw [hOC, ← IsScalarTower.algebraMap_apply O O' Ω', IsScalarTower.algebraMap_apply O Ω Ω']; rfl
  have hT0 : IsTestPt p R (RC.restrictScalars O) :=
    ⟨hcl, ⟨v, hv, hvp⟩, hadic, fun a ha => hmap _ (hR a ha)⟩
  have hfacts := H C (RC.restrictScalars O) hT0
    (fun τ => (algebraMap O' C).toMonoidWithZeroHom.comp (χ₀ τ)) (by
      intro τ a o ho
      have hm : χ₀ τ a - algebraMap O O' o ∈ IsLocalRing.maximalIdeal O' := by
        rw [← IsLocalRing.residue_eq_zero_iff, map_sub, hχ₀, RingHom.comp_apply, ← ho,
          IsLocalRing.ResidueField.map_residue, sub_self]
      have he : (((algebraMap O' C).toMonoidWithZeroHom.comp (χ₀ τ)) a : C) - algebraMap O C o =
          algebraMap O' C (χ₀ τ a - algebraMap O O' o) := by
        rw [map_sub]; rfl
      rw [he]
      exact ⟨Subalgebra.algebraMap_mem RC _, fun t ht =>
        not_unit_of_mem_maximalIdeal RC v hv hvp hp0' hpn' hm t ht⟩)
  rw [bc_bc (O := O) (O' := O') (Ω' := Ω') D (R'.restrictScalars O) RC hmap]
  refine facts_of_restrict (O := O) (O' := O') (Ω := C) _ RC _ _ _ _ ?_
  have hw : algebraMap Ω' C (algebraMap O' Ω' (algebraMap O O' w)) = algebraMap O C w := (hOC w).symm
  have hχ : (fun (τ : Sg) (a : F) => algebraMap Ω' C (algebraMap O' Ω' (χ₀ τ a))) =
      fun τ a => ((algebraMap O' C).toMonoidWithZeroHom.comp (χ₀ τ)) a := by
    funext τ a
    rw [← IsScalarTower.algebraMap_apply O' Ω' C]; rfl
  rw [hw, hχ]
  exact hfacts
end GlobalTheory.CompanionTheory.Ar.Num.PreFamExt

-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TsField.exists_killing_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:17:16.281418+00:00
-- url     : https://prove2.me/submissions/6ecee715-1f9a-4611-9c0e-0b10badb2220

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_b5.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharValMultiplicativeStatement
import Definitions.hex_aa.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CompactCentralizerTranslate
import Definitions.hex_82.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsSurjectiveZmodOfNeZero
import Definitions.hex_8d.hex_68.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusKernelPrimeQuotient
import Theorems.hex_5a.hex_cf.Thm_GlobalTheory_CompanionTheory_Ar_TsField_exists_ideal_eq_iff
import Theorems.hex_10.hex_5e.Thm_GlobalTheory_CompanionTheory_Ar_TsField_exists_universal_point
import Theorems.hex_75.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_TsField_spMap_comp_base
import Theorems.hex_c7.hex_9e.Thm_GlobalTheory_T_charVal_multiplicative
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TsField
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : Type} [AddCommGroup X]
  {k : Type} [Field k]
namespace GlobalTheory.CompanionTheory.Ar.TsField
theorem _root_.solution [IsSeparated G.hom] (u : splitTorus S X ⟶ G) [IsMonHom u] (b : Sp k ⟶ S) :
    ∃ J : Ideal (AddMonoidAlgebra k X), ∀ (A : Type) [CommRing A] (ρ : AddMonoidAlgebra k X →+* A)
      (a : Sp A ⟶ S), a = spMap (ρ.comp (algebraMap k (AddMonoidAlgebra k X))) ≫ b →
      ∀ t : Over.mk a ⟶ splitTorus S X, (∀ χ, charVal t χ = ρ (AddMonoidAlgebra.single χ 1)) →
        (t ≫ u = 1 ↔ J ≤ RingHom.ker ρ) := by
  obtain ⟨t₀, ht₀⟩ := exists_universal_point (X := X) b
  obtain ⟨J, hJ⟩ := exists_ideal_eq_iff (t₀ ≫ u) (1 : _ ⟶ G)
  refine ⟨J, fun A _ ρ a ha t ht => ?_⟩
  rw [← spMap_comp_base] at ha
  subst ha
  rw [← hJ A ρ]
  let h : Over.mk (spMap ρ ≫ spMap (algebraMap k (AddMonoidAlgebra k X)) ≫ b) ⟶
      Over.mk (spMap (algebraMap k (AddMonoidAlgebra k X)) ≫ b) := Over.homMk (spMap ρ)
  have e : t = h ≫ t₀ := by
    refine (GlobalTheory.T.charVal_multiplicative S X A _).1 _ _ fun χ => ?_
    rw [ht, (GlobalTheory.T.charVal_multiplicative S X _ _).2.2.2.2.2 A ρ t₀ (h ≫ t₀) rfl χ, ht₀]
  have e1 : (1 : Over.mk (spMap ρ ≫ spMap (algebraMap k (AddMonoidAlgebra k X)) ≫ b) ⟶ G) = h ≫ 1 :=
    (MonObj.comp_one h).symm
  rw [e, Category.assoc, e1]
  constructor
  · intro h'
    exact congrArg (fun q => q.left) h'
  · intro h'
    ext1
    exact h'
end GlobalTheory.CompanionTheory.Ar.TsField

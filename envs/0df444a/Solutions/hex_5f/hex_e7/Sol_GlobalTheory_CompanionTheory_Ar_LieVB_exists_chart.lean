-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieVB.exists_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:09:12.726337+00:00
-- url     : https://prove2.me/submissions/2280e966-0e61-4d8b-bf2c-cdaac5895b7c

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_bd.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOnDualAndBidual
import Definitions.hex_22.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueSemilinearStatement
import Definitions.hex_b4.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChangeStatement
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
import Theorems.hex_a9.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_exists_tr
import Theorems.hex_74.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_LieFin_exists_tr
import Theorems.hex_b4.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_lieModel_exists
import Theorems.hex_49.hex_da.Thm_GlobalTheory_T_lie_model_finite_base_change


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieVB
open GlobalTheory.CompanionTheory.Ar.LieTangent
variable {X : Scheme.{0}} {G : Over X} [GrpObj G]
variable [Smooth G.hom]
variable [IsCommMonObj G]
namespace GlobalTheory.CompanionTheory.Ar.LieVB
theorem _root_.solution (G : Over X) [GrpObj G] [Smooth G.hom] [IsCommMonObj G] (y : X) :
    ∃ (R : Type) (_ : CommRing R) (x : Sp R ⟶ X) (_ : IsOpenImmersion x) (F : Type) (_ : AddCommGroup F)
      (_ : Module R F) (_ : LieModel G x F) (n : ℕ) (_ : Module.Basis (Fin n) R F), y ∈ x.opensRange := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hy, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ y) isOpen_univ
  replace hU : IsAffineOpen U := hU
  let R₀ : Type := Γ(X, U)
  let x₀ : Sp R₀ ⟶ X := hU.fromSpec
  have : IsOpenImmersion x₀ := inferInstanceAs (IsOpenImmersion hU.fromSpec)
  obtain ⟨F₀, _, _, ⟨M₀⟩⟩ := lieModel_exists X G R₀ x₀
  obtain ⟨hfin, hproj, hbc⟩ := GlobalTheory.T.lie_model_finite_base_change X G R₀ x₀ F₀ M₀
  let P : PrimeSpectrum R₀ := hU.primeIdealOf ⟨y, hy⟩
  have hP : x₀ P = y := hU.fromSpec_primeIdealOf ⟨y, hy⟩
  haveI : Module.FinitePresentation R₀ F₀ := Module.finitePresentation_of_projective R₀ F₀
  haveI : Module.Free (Localization.AtPrime P.asIdeal) (LocalizedModule P.asIdeal.primeCompl F₀) :=
    Module.free_of_flat_of_isLocalRing
  obtain ⟨f, hf, hfree, -⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    P.asIdeal.primeCompl (LocalizedModule.mkLinearMap P.asIdeal.primeCompl F₀) (Localization.AtPrime P.asIdeal)
  let R : Type := Localization.Away f
  let x : Sp R ⟶ X := spMap (algebraMap R₀ R) ≫ x₀
  have hopen : IsOpenImmersion (spMap (algebraMap R₀ R)) :=
    inferInstanceAs (IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R₀ (Localization.Away f)))))
  have hx : IsOpenImmersion x := inferInstance
  obtain ⟨F, _, _, ⟨MF⟩⟩ := lieModel_exists X G R x
  obtain ⟨β, hβ⟩ := exists_tr x₀ x (algebraMap R₀ R) rfl M₀ MF
  letI : Module R₀ F := Module.compHom F (algebraMap R₀ R)
  haveI : IsScalarTower R₀ R F :=
    ⟨fun s r e => by
      rw [Algebra.smul_def, mul_smul]
      rfl⟩
  let β' : F₀ →ₗ[R₀] F :=
    { toFun := β
      map_add' := β.map_add
      map_smul' := fun r e => β.map_smulₛₗ r e }
  have hb : IsBaseChange R β' := hbc R F MF β' hβ
  haveI : IsLocalizedModule (Submonoid.powers f) β' :=
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers f) R β').2 hb
  have e : LocalizedModule (Submonoid.powers f) F₀ ≃ₗ[R] F :=
    (IsLocalizedModule.linearEquiv (Submonoid.powers f)
      (LocalizedModule.mkLinearMap (Submonoid.powers f) F₀) β').extendScalarsOfIsLocalization
      (Submonoid.powers f) R
  haveI : Module.Free R F := Module.Free.of_equiv e
  haveI : Module.Finite R F := (GlobalTheory.T.lie_model_finite_base_change X G R x F MF).1
  have hmem : P ∈ Set.range (spMap (algebraMap R₀ R)) := by
    have := PrimeSpectrum.localization_away_comap_range R f
    have h2 : P ∈ PrimeSpectrum.basicOpen f := hf
    rw [← SetLike.mem_coe, ← this] at h2
    exact h2
  obtain ⟨t, ht⟩ := hmem
  haveI : Nontrivial R := PrimeSpectrum.nontrivial t
  refine ⟨R, inferInstance, x, hx, F, inferInstance, inferInstance, MF, _, Module.finBasis R F, ?_⟩
  refine ⟨t, ?_⟩
  change (spMap (algebraMap R₀ R) ≫ x₀) t = y
  rw [Scheme.Hom.comp_apply, ht, hP]
end GlobalTheory.CompanionTheory.Ar.LieVB

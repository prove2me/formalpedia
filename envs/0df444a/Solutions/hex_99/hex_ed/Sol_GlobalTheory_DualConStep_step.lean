-- Prove2me | solution 1 for GlobalTheory.DualConStep.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T21:49:03.132482+00:00
-- url     : https://prove2.me/submissions/ae9354a5-d471-4ef8-b219-30aced53b277

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_7d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcObjIsAbelianScheme
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeAndRelDimOfIsGrpPullback
import Definitions.hex_72.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasProperSmoothDualRepresentativeFinAffineOfIsEmStatement
import Definitions.hex_88.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRelAmpleOfAffineOpenMeetsFibresStatement
import Definitions.hex_46.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReducedFiniteTypeIntFiniteIndexProdNormalDomainsStatement
import Definitions.hex_58.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasRepresentingSchemePinchedBaseStatement
import Definitions.hex_4b.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDualRepresentativeOfRelAmpleNoetherianStatement
import Definitions.hex_58.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasProperSmoothDualRepOfFiniteProductAlgebrasStatement
import Definitions.hex_0a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasProperSmoothDualRepresentativeGrpPullbackIffStatement
import Definitions.hex_5c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasProperSmoothDualRepresentativeNoetherianInduc
import Theorems.hex_d1.hex_e3.Thm_GlobalTheory_DualConStep_conductor_mul
import Theorems.hex_bb.hex_4f.Thm_GlobalTheory_DualConStep_hasRepAF_factor
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_16.hex_9c.Thm_GlobalTheory_T_hasProperSmoothDualRep_of_finite_product_algebras
import Theorems.hex_69.hex_5a.Thm_GlobalTheory_T_hasProperSmoothDualRepresentativeFinAffine_of_isEmpty
import Theorems.hex_e1.hex_e6.Thm_GlobalTheory_T_hasRepresentingScheme_pinchedBase
import Theorems.hex_e3.hex_36.Thm_GlobalTheory_T_reduced_finiteType_int_exists_finite_prod_normalDomains_nonzero_conductor
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DualConStep
namespace GlobalTheory.DualConStep
theorem _root_.solution : ∀ (R : Type) [CommRing R] [Algebra.FiniteType ℤ R] [IsReduced R] (A : Over (Sp R)) [GrpObj A] (g : ℕ), IsAbelianScheme A → SmoothOfRelativeDimension g A.hom → ∀ V : A.left.Opens, IsAffineOpen V → (∀ s : Sp R, ∃ x ∈ V, A.hom x = s) → (∀ J : Ideal R, J ≠ ⊥ → HasRep A g (Over.mk (spMap (Ideal.Quotient.mk J)))) → HasRep A g (𝟙_ _) := by
  intro R _ _ _ A _ g hA hg V hV hVs hJ
  haveI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  rcases subsingleton_or_nontrivial R with hR | hR
  · haveI : IsEmpty (𝟙_ (Over (Sp R))).left := inferInstanceAs (IsEmpty (PrimeSpectrum R))
    obtain ⟨B, b, P, hP, hG, -⟩ := GlobalTheory.T.hasProperSmoothDualRepresentativeFinAffine_of_isEmpty _ A (𝟙_ _) g this
    exact ⟨B, b, P, hP, hG⟩
  obtain ⟨n, D, iR, iA, hD, hinj, a, ha0, ha⟩ := GlobalTheory.T.reduced_finiteType_int_exists_finite_prod_normalDomains_nonzero_conductor R
  have hfac : ∀ i, HasRepAF A g (Over.mk (spMap (algebraMap R (D i)))) := by
    intro i
    obtain ⟨h1, h2, h3⟩ := hD i
    haveI : IsNoetherianRing (D i) := by
      haveI : Algebra.FiniteType R (D i) := inferInstance
      exact Algebra.FiniteType.isNoetherianRing R (D i)
    exact hasRepAF_factor R A g hA hg V hV hVs (D i)
  haveI : ∀ i, Module.Finite R (D i) := fun i ↦ (hD i).2.2
  have hprod := GlobalTheory.T.hasProperSmoothDualRep_of_finite_product_algebras R A g hA n D hfac
  have hac : a ∈ conductor R (∀ i, D i) := ha
  have hc : conductor R (∀ i, D i) ≠ ⊥ := fun h ↦ ha0 (by rw [h] at hac; exact (Submodule.mem_bot R).1 hac)
  exact GlobalTheory.T.hasRepresentingScheme_pinchedBase R A g hA hg (∀ i, D i) hinj _ conductor_mul hprod (hJ _ hc)
end GlobalTheory.DualConStep

-- Prove2me | solution 1 for GlobalTheory.Poinc.ThetaOne.basis_BF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:31:34.457891+00:00
-- url     : https://prove2.me/submissions/d69c9ef4-51bb-445e-8e50-4f2d09d13751

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_93.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistedPrincipalPolarisationSectionsBaseChange
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_dd.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueScalar
import Theorems.hex_c1.hex_82.Thm_GlobalTheory_Poinc_ThetaOne_isPullSecLC_pullTo
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_07.hex_8b.Thm_Formalism_MainNotions_WeightFamilies_AdmFK_toF
import Theorems.hex_10.hex_fe.Thm_Formalism_MainNotions_WeightFamilies_MeanLogSupLowerBoundFamilyGivenPolynomial_toF
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.TorRef
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.ThetaOne
open GlobalTheory.FieldBaseChange ReciprocityTheory.ChartRestriction.G.DVR
variable {V₁ : Type} [CommRing V₁] [IsDomain V₁]
namespace GlobalTheory.Poinc.ThetaOne
theorem _root_.solution (D : DegPre V₁) (θ : SecOver D.P.A.hom (LB.LinComb D.P.L (D.famφB 0) (DegPre.famε 1)))
    (hθ : ∀ (R' : Type) [CommRing R'] (f : V₁ →+* R') θ',
      IsPullSecLC D.P.L (D.famφB 0) (DegPre.famε 1) (snd (Over.mk (Spec.map (CommRingCat.ofHom f))) D.P.A).left θ θ' →
      OneBasisAt D f θ')
    (F : Type) [Field F] [Algebra (FractionRing V₁) F] :
    IsSecBasis (T := TF (R := V₁) F) (A := D.P.A) _
      (fun _ : Fin 1 => (termF D F 1 0 θ : LB.Sec (LB.LinComb D.P.L (DegPre.famφ D F 0) (DegPre.famε 1)))) := by
  have gen : ∀ (t : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of V₁)), t = Spec.map (CommRingCat.ofHom (toF (V₁ := V₁) F)) →
      ∀ (hp : (snd (Over.mk t) D.P.A).left ≫ D.P.A.hom =
          (fst (Over.mk t) D.P.A).left ≫ Spec.map (CommRingCat.ofHom (toF (V₁ := V₁) F)))
        (φ : Fin 4 → ((Over.mk t ⊗ D.P.A).left ⟶ D.P.A.left))
        (hφ : ∀ i, φ i = (snd (Over.mk t) D.P.A).left ≫ D.famφB 0 i),
      IsSecBasis (T := Over.mk t) (A := D.P.A) _
        (fun _ : Fin 1 => (pullOver D.P.L (DegPre.famε 1) hp hφ θ : LB.Sec (LB.LinComb D.P.L φ (DegPre.famε 1)))) := by
    rintro t rfl hp φ hφ
    obtain rfl : φ = fun i => (snd (Over.mk (Spec.map (CommRingCat.ofHom (toF (V₁ := V₁) F)))) D.P.A).left ≫ D.famφB 0 i :=
      funext hφ
    exact hθ F (toF F) _ (isPullSecLC_pullTo D _ θ)
  exact gen _ (tF_hom F) (prB_hom' D F) _ (famφ_prB D F 0)
end GlobalTheory.Poinc.ThetaOne

-- Prove2me | solution 1 for GlobalTheory.UnitTheta.exists_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:09:55.105185+00:00
-- url     : https://prove2.me/submissions/fceb3482-7a6f-4ab4-b9b1-6f227f472250

import Mathlib
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_2b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueSpecializes
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_1f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantBoundedByShortestVectorStatement
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_02.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UnitThetaConstantsGenerateIntegralTorsionImports
import Definitions.hex_88.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPrimitiveScalingStatement
import Definitions.hex_f6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionFramePowEqIntegralGeneratorStatement
import Definitions.hex_c5.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSectionOfBaseProductSectionStatement
import Definitions.hex_28.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMemNonzeroLocusFibreOfSecBasisStatement
import Definitions.hex_d5.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaSectionNonzeroLocusSpecialFibreIffStatement
import Definitions.hex_73.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGoodTorsionTranslateOfSectionStatement
import Definitions.hex_f2.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecialFibreProjectionAbelianPartStatement
import Definitions.hex_55.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PointDescendsToValuationRingStatement
import Definitions.hex_0c.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorsionLiftSpecialFibreOfGenericRationalStatement
import Definitions.hex_62.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaModelTorsionRationalOverFractionFieldStatement
import Definitions.hex_0f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLabelOfPowEqOneStatement
import Definitions.hex_d3.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModelPointExtendsTorsionPointMulStatement
import Definitions.hex_22.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClosureEqKerOfMeetsTorsionCosetsStatement
import Definitions.hex_13.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UnitThetaConstantsGenerateIntegralTorsion
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_16.hex_c5.Thm_GlobalTheory_T_exists_good_torsion_translate_of_section
import Theorems.hex_7c.hex_2c.Thm_GlobalTheory_T_exists_specialFibre_projection_abelianPart
import Theorems.hex_60.hex_a2.Thm_GlobalTheory_T_exists_thetaSection_nonzeroLocus_specialFibre_iff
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UnitTheta
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {p : ℕ} [Fact p.Prime]
  {y₀ : S.R →+* PadicAlgCl p}
namespace GlobalTheory.UnitTheta
theorem _root_.solution (hL : Laws) {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    {D : DegData V (IsLocalRing.maximalIdeal V)} {A : PolAV (Sp (FractionRing V))} {G : Over (Sp V)} [GrpObj G]
    [IsCommMonObj G] (U : Unif (IsLocalRing.maximalIdeal V) D A G) (ϑ : H0 U.LG.L 1)
    (hϑ : ∃ z ∈ nonzeroLocus ϑ, G.hom z = IsLocalRing.closedPoint V) {κ : Type} [Field κ] [IsAlgClosed κ]
    (f : V →+* κ) (hf : IsLocalHom f) {n : ℕ} (hn : 2 ≤ n) (hκ : (n : κ) ≠ 0) (c : Over.mk (spMap f) ⟶ G) :
    ∃ x : Over.mk (spMap f) ⟶ G, x ^ n = 1 ∧ (c * x).left (IsLocalRing.closedPoint κ) ∈ nonzeroLocus ϑ := by
  have := U.smooth
  obtain ⟨θ, hθ⟩ := GlobalTheory.T.exists_thetaSection_nonzeroLocus_specialFibre_iff hL.globalFns V D A G U ϑ
  obtain ⟨π, hπ, hlift⟩ := GlobalTheory.T.exists_specialFibre_projection_abelianPart V D.toPre G (U.gt 0) κ f hf
  obtain ⟨b, hb, hb'⟩ := GlobalTheory.T.exists_good_torsion_translate_of_section hL.polBaseChange hL.goodPt _ D.toPre.P θ κ (spMap f) n hn hκ (by
    obtain ⟨z, hz, e⟩ := hϑ
    have hm : IsLocalRing.maximalIdeal V ^ (0 + 1) = IsLocalRing.maximalIdeal V := pow_one _
    have : Nontrivial (V ⧸ IsLocalRing.maximalIdeal V ^ (0 + 1)) :=
      Ideal.Quotient.nontrivial_iff.2 (by rw [hm]; exact (IsLocalRing.maximalIdeal.isMaximal V).ne_top)
    have hcl : ∀ s : Sp (V ⧸ IsLocalRing.maximalIdeal V ^ (0 + 1)),
        thick V (IsLocalRing.maximalIdeal V) 0 s = IsLocalRing.closedPoint V := fun s =>
      PrimeSpectrum.ext ((IsLocalRing.maximalIdeal.isMaximal V).eq_of_le
        (Ideal.IsPrime.ne_top (PrimeSpectrum.isPrime _)) fun a ha => by
          show Ideal.Quotient.mk _ a ∈ s.asIdeal
          rw [Ideal.Quotient.eq_zero_iff_mem.2 (hm.ge ha)]
          exact zero_mem _).symm
    obtain ⟨s⟩ : Nonempty (Sp (V ⧸ IsLocalRing.maximalIdeal V ^ (0 + 1))) :=
      inferInstanceAs (Nonempty (PrimeSpectrum _))
    obtain ⟨y, hy, hy'⟩ := Scheme.exists_preimage_of_isPullback
      (IsPullback.of_hasPullback G.hom (thick V (IsLocalRing.maximalIdeal V) 0)) z s (e.trans (hcl s).symm)
    refine ⟨_, (hθ y).1 (by
      show pullback.fst G.hom (thick V (IsLocalRing.maximalIdeal V) 0) y ∈ _
      rw [hy]; exact hz), IsLocalRing.closedPoint κ, ?_⟩
    exact (IsLocalRing.comap_closedPoint f).trans ((hcl _).symm.trans
      (congrArg (fun g => g y) (Over.w (U.gt 0).pG)).symm)) (π c)
  obtain ⟨x, hx, rfl⟩ := hlift n (by omega) b hb
  obtain ⟨y, y₁, y₂⟩ := hπ (c * x)
  refine ⟨x, hx, ?_⟩
  rw [← y₁]
  refine (hθ _).2 ?_
  have := hb' (x := IsLocalRing.closedPoint κ) trivial
  rw [← map_mul, ← y₂] at this
  exact this
end GlobalTheory.UnitTheta

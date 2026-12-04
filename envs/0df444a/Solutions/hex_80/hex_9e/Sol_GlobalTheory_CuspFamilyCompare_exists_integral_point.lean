-- Prove2me | solution 1 for GlobalTheory.CuspFamilyCompare.exists_integral_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:04:04.326455+00:00
-- url     : https://prove2.me/submissions/4079f995-50b5-4c83-93cc-0e9a65ed11a6

import Mathlib
import Definitions.hex_ff.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_PairingSsNu
import Definitions.hex_70.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_MonomialNorms
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_34.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SplitTorusToAbelianVarietyConst
import Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsSmulPtSmulPt
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_ef.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsLocalRingDual
import Definitions.hex_1f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcDatumArcLieBasis
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_ab.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InputExistsOfMemberExists
import Theorems.hex_38.hex_db.Thm_GlobalTheory_IsGenericPointHom_fractionField
import Theorems.hex_85.hex_24.Thm_GlobalTheory_Published_SemiAbelianHomExtension_fractionField
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_27.hex_fd.Thm_GlobalTheory_TorusConst_exists_extension
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj Formalism.L2.Pj.QAt Formalism.L2.Pj.abelian₂ Formalism.L2.LamCM Formalism.MainNotions Formalism.BasicNotions
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke
open GlobalTheory GlobalTheory.CuspFamilyCompare
namespace GlobalTheory.CuspFamilyCompare
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (X : Over (Sp (𝓞 K))), IsProper X.hom → ∀ x : Sp K ⟶ X.left, x ≫ X.hom = gmap K → ∃ s : 𝟙_ (Over (Sp (𝓞 K))) ⟶ X, x = gmap K ≫ s.left := by
  intro K _ _ X hX x hx
  let R : CommRingCat.{0} := CommRingCat.of (𝓞 K)
  have hZ : ∀ z : Spec R, ValuationRing ((Spec R).presheaf.stalk z) := fun z => by
    letI : Algebra (𝓞 K) ((Spec R).presheaf.stalk z) := StructureSheaf.stalkAlgebra (𝓞 K) z
    have : z.asIdeal.IsPrime := PrimeSpectrum.isPrime (R := 𝓞 K) z
    have : IsLocalization.AtPrime ((Spec R).presheaf.stalk z) z.asIdeal := StructureSheaf.IsLocalization.to_stalk (𝓞 K) z
    have hd : IsDedekindDomain ((Spec R).presheaf.stalk z) := IsLocalization.AtPrime.isDedekindDomain (𝓞 K) z.asIdeal _
    exact ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain ((Spec R).presheaf.stalk z)).out 2 1).1 hd
  obtain ⟨e, he⟩ := IsGenericPointHom.fractionField (𝓞 K) K
  obtain ⟨U, hU, f, h1, h2⟩ := spread_out_of_isGermInjective' (𝟙 (Spec R)) X.hom (x := genericPoint _) (e.inv ≫ x)
    (by rw [Category.assoc, hx, Category.comp_id, Iso.inv_comp_eq]; exact he.symm)
  have : Nonempty U.toScheme := ⟨⟨_, hU⟩⟩
  have : X.left.IsSeparated := ⟨by
    rw [← terminal.comp_from X.hom]
    infer_instance⟩
  obtain ⟨g, g1, g2⟩ := TorusConst.exists_extension hZ U.ι (𝟙 _) X.hom f h2
  refine ⟨Over.homMk g g2, ?_⟩
  rw [Iso.inv_comp_eq, ← g1, ← Category.assoc (U.fromSpecStalkOfMem _ _), Scheme.Opens.fromSpecStalkOfMem_ι,
    ← Category.assoc, he] at h1
  exact h1
end GlobalTheory.CuspFamilyCompare

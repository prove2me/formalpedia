-- Prove2me | solution 1 for GlobalTheory.SS.potModel_isSemiAbelian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:33:43.091734+00:00
-- url     : https://prove2.me/submissions/3696e2c3-742a-4441-8935-af904c46c677

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_9c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsogenousRetractPolarisedFiniteExtStatement
import Definitions.hex_35.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PotentialSemiAbelianReductionOfIsogenyStatement
import Definitions.hex_34.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PotentialSemiAbelianReductionOfRetractStatement
import Definitions.hex_8c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteDvrIntegralClosureFiniteStatement
import Definitions.hex_d2.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PotentialSemiAbelianModelOfSymmetryHypStatement
import Definitions.hex_46.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianVarietyPotentialSemiAbelianModel
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_7f.hex_a9.Thm_GlobalTheory_T_exists_complete_dvr_integral_closure_finite
import Theorems.hex_4d.hex_a8.Thm_GlobalTheory_T_exists_isogenous_retract_polarised_finiteExt
import Theorems.hex_b6.hex_b9.Thm_GlobalTheory_T_potentialSemiAbelianModel_of_symmetryHyp
import Theorems.hex_a3.hex_5b.Thm_GlobalTheory_T_potentialSemiAbelianReduction_of_isogeny
import Theorems.hex_63.hex_5b.Thm_GlobalTheory_T_potentialSemiAbelianReduction_of_retract
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS
open GlobalTheory GlobalTheory.SS
namespace GlobalTheory.SS
theorem _root_.solution : ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (IsLocalRing.maximalIdeal V) V] (K : Type) [Field K] [CharZero K] [Algebra V K] [IsFractionRing V K] (A : Over (Spec (CommRingCat.of K))) [GrpObj A], IsAbelianScheme A → PotModel V K A (fun _ _ _ G _ => IsSemiAbelian G) := by
  intro V _ _ _ _ K _ _ _ _ A _ hA
  obtain ⟨L, _, _, _, B, _, Q, g, m, i, r, i', r', hp, hs, hsB, hi, hr, hm, hri, hi', hr', hir, hS⟩ :=
    GlobalTheory.T.exists_isogenous_retract_polarised_finiteExt K A hA
  obtain ⟨W, _, _, _, _, _, _, _, -, -, -, -, -, hup⟩ := GlobalTheory.T.exists_complete_dvr_integral_closure_finite V K L
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  letI := Q.grp
  have hQ := GlobalTheory.T.potentialSemiAbelianModel_of_symmetryHyp W L Q hS
  have hB := GlobalTheory.T.potentialSemiAbelianReduction_of_retract W L B Q.A i' r' hi' hr' hir hQ
  have hAL : IsAbelianScheme ((Over.pullback (spMap (algebraMap K L))).obj A) := by
    have := hA.comm
    have := hA.smooth
    have := hA.proper
    have := hA.geomConnected
    exact
      { comm := Functor.isCommMonObj_obj
        smooth := by change Smooth (pullback.snd A.hom _); infer_instance
        proper := by change IsProper (pullback.snd A.hom _); infer_instance
        geomConnected := by change GeometricallyConnected (pullback.snd A.hom _); infer_instance }
  exact hup A _ (GlobalTheory.T.potentialSemiAbelianReduction_of_isogeny W L _ B g m hAL hp hs hsB i r hi hr hm hri hB)
end GlobalTheory.SS

-- Prove2me | solution 1 for Formalism.MainNotions.DIV.HypG_of_WtHyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:58:30.301371+00:00
-- url     : https://prove2.me/submissions/b9b06d2f-d00c-4d46-be99-73fc9f8ad267

import Mathlib
import Definitions.hex_26.hex_14.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ParahoricIdxZ
import Definitions.hex_5b.hex_e3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DatumConjInv
import Definitions.hex_b6.hex_5a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DatumBlockEigen
import Definitions.hex_48.hex_3a.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_LemmaU
import Definitions.hex_88.hex_a6.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_UMultOne
import Definitions.hex_d3.hex_ec.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_FamilyAuxiliaryPrimeSize
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
import Definitions.hex_cc.hex_31.Def_Formalism_SharpRestriction_Divisibility_KudlaSiegelWeil
import Definitions.hex_07.hex_2e.Def_Formalism_SharpRestriction_Divisibility_CanonicalTranslateJets
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_14.hex_c9.Def_Formalism_SharpRestriction_Divisibility_GoodPartEigenspaceKernelSplitting
import Definitions.hex_82.hex_ea.Def_Formalism_DoubleCosetMeasures_StatementV
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_7a.hex_d4.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_FreeFamilyOfLeavesAndAdmissible
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions MeasureTheory Matrix ComplexConjugate
namespace Formalism.MainNotions.DIV
theorem _root_.solution {D : D7} (T : ThetaX D) (hW : Formalism.MainNotions.ZetaProductPairs.WtHyp T) (j : ℕ) (hj : j + 1 ≤ D.R.m)
    (τ : D.what₂.Tau) (al be ga de : List ℚ) (c c' : ℚ)
    (h1 : ∀ a, (TH.lamA al be ga de a + c, a.isLeft) ∈ (Formalism.MainNotions.ZetaProductPairs.parD T).Dpar j τ)
    (h2 : ∀ a, (TH.lamA' D.R.t al be ga de a + c', a.isLeft) ∈ (Formalism.MainNotions.ZetaProductPairs.parD T).Dpar (j + 1) τ)
    (hp : al.length + be.length = (sigYD D.R j).1) (hq : ga.length + de.length = (sigYD D.R j).2)
    (hn : al.length + be.length + ga.length + de.length = D.R.rankY j) :
    TH.HypG D.R.t al be ga de := by
  have sb : ∀ {p q : ℕ} (a b : TH.Ix p q), ¬ TH.sameBlock a b → a.isLeft ≠ b.isLeft := by
    intro p q a b
    cases a <;> cases b <;> simp [TH.sameBlock]
  have hM : (((al.length + be.length + ga.length + de.length + D.R.t : ℕ) : ℝ)) ^ 3 ≤
      ((D.R.rankY D.R.m : ℝ)) ^ 3 := by
    have : al.length + be.length + ga.length + de.length + D.R.t ≤ D.R.rankY D.R.m := by
      rw [hn]
      unfold Ranks.rankY
      have := Nat.mul_le_mul_right D.R.t hj
      nlinarith
    gcongr
  refine ⟨fun a b hab => ?_, fun a b hab => ?_, fun a b hab => ?_⟩
  · have k := (hW.2.2 j (by omega) τ _ (h1 a) _ (h1 b) (sb a b hab)).1
    have e : TH.lamA al be ga de a + c - (TH.lamA al be ga de b + c) =
        TH.lamA al be ga de a - TH.lamA al be ga de b := by ring
    simp only [e] at k
    exact lt_of_le_of_lt hM k
  · have k := (hW.2.2 (j + 1) hj τ _ (h2 a) _ (h2 b) (sb a b hab)).1
    have e : TH.lamA' D.R.t al be ga de a + c' - (TH.lamA' D.R.t al be ga de b + c') =
        TH.lamA' D.R.t al be ga de a - TH.lamA' D.R.t al be ga de b := by ring
    simp only [e] at k
    exact lt_of_le_of_lt hM k
  · have k := (hW.2.2 j (by omega) τ _ (h1 a) _ (h1 b) (sb a b hab)).2
    have e : TH.lamA al be ga de a + c - (TH.lamA al be ga de b + c) =
        TH.lamA al be ga de a - TH.lamA al be ga de b := by ring
    simp only [e] at k
    have e1 : ((al.length + be.length + ga.length + de.length : ℕ) : ℝ) = (D.R.rankY j : ℝ) := by
      rw [hn]
    have e2 : ((min (al.length + be.length) (ga.length + de.length) : ℕ) : ℝ) =
        ((min (sigYD D.R j).1 (sigYD D.R j).2 : ℕ) : ℝ) := by rw [hp, hq]
    rw [e1, e2]
    exact k
end Formalism.MainNotions.DIV

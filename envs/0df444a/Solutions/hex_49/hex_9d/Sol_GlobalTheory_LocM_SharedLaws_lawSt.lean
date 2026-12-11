-- Prove2me | solution 1 for GlobalTheory.LocM.SharedLaws.lawSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T20:58:38.260381+00:00
-- url     : https://prove2.me/submissions/ac199538-4e3c-4c1e-98ba-9202840b55d0

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_b3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GradedLineBundleExistsStatement
import Definitions.hex_4a.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyOfModToModIso
import Definitions.hex_ab.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegers
import Definitions.hex_58.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompNonemptyFiniteGenFrTrdeg
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_c6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProperToroidalModelStructureMap
import Theorems.hex_90.hex_d2.Thm_GlobalTheory_LocM_SharedLaws_finite_maximal
import Theorems.hex_42.hex_93.Thm_GlobalTheory_LocM_SharedLaws_nonempty_maximal
import Theorems.hex_18.hex_45.Thm_GlobalTheory_LocM_SharedLaws_noetherianSpace
import Theorems.hex_de.hex_aa.Thm_GlobalTheory_LocM_SharedLaws_setOf_not_inQ
import Theorems.hex_30.hex_4f.Thm_GlobalTheory_LocM_SharedLaws_nonempty_special
import Theorems.hex_69.hex_53.Thm_GlobalTheory_LocM_SharedLaws_abP_of_isGenP
import Theorems.hex_25.hex_20.Thm_GlobalTheory_LocM_SharedLaws_isFiniteQC_toMod
import Theorems.hex_72.hex_5d.Thm_GlobalTheory_LocM_SharedLaws_nrm_nonneg
import Theorems.hex_10.hex_0d.Thm_GlobalTheory_LocM_SharedLaws_nrm_le_one
import Theorems.hex_d5.hex_4e.Thm_Formalism_FrobeniusOrbits_conjE_apply
import Theorems.hex_d1.hex_09.Thm_Formalism_HC_HostAx_conjE_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_fe.hex_c6.Thm_GlobalTheory_AdicColimit_IsAdicColimit_of_iso
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_3d.hex_01.Thm_GlobalTheory_GenericSectionBasis_HasBasis_of_iso
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_f8.hex_be.Thm_GlobalTheory_IsAmpleLB_noetherianSpace
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_8d.hex_0b.Thm_GlobalTheory_ModelPresentation_nonempty_ofMod_toMod_iso
import Theorems.hex_94.hex_54.Thm_GlobalTheory_ModelSum_rank_eq
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_48.hex_84.Thm_GlobalTheory_MulSplit_Descends_of_iso
import Theorems.hex_e2.hex_dd.Thm_GlobalTheory_PrimitiveOverField_Ac_of_iso
import Theorems.hex_34.hex_70.Thm_GlobalTheory_QCoh_IsFiniteQC_of_iso
import Theorems.hex_fc.hex_8b.Thm_GlobalTheory_QCoh_IsFlatOver_of_iso
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_ac.hex_42.Thm_GlobalTheory_SecTwist_Bas_of_iso
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d8.hex_da.Thm_GlobalTheory_Serre_IsLinearPullback_of_iso
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_6d.hex_36.Thm_GlobalTheory_T_graded_line_bundle_exists
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_d6.hex_b1.Thm_GlobalTheory_VB_IsMaxSubDeg_of_iso
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_48.hex_3e.Thm_GlobalTheory_VB_IsVB_isFiniteQC
import Theorems.hex_d8.hex_45.Thm_GlobalTheory_VB_IsVB_of_iso
import Theorems.hex_49.hex_30.Thm_GlobalTheory_VB_isVB_toMod
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open TopologicalSpace
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.SharedLaws
namespace GlobalTheory.LocM.SharedLaws
theorem _root_.solution : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (p : ℕ), ∀ ct : At S κ p, LawSt ct := by
  intro D A N j S κ p ct
  have h1 : 1 ≤ S.Dw.p + S.Dw.q := by have := S.rank_eq; have := S.two_le; omega
  refine ⟨fun F f y => nrm_nonneg _ _ f y, ?_, fun l => ?_, fun x hx => abP_of_isGenP ct.hp.ne_zero ct.hW _ x hx,
    fun Z => ?_, fun Z => ?_, ?_⟩
  · rintro Z F f ⟨g₀, rfl⟩ y
    haveI := isFiniteQC_toMod Z F
    exact nrm_le_one ct.hp.ne_zero Z F.toMod g₀ y
  · have h := GlobalTheory.T.graded_line_bundle_exists _ _ _ _ p ct.W ct.hp ct.hW _ _ ct.YY ct.isYY.2.1 (ct.expo l)
    have hv := GlobalTheory.VB.isVB_toMod h.choose_spec.1
    haveI := hv.isFiniteQC
    obtain ⟨e⟩ := GlobalTheory.ModelPresentation.nonempty_ofMod_toMod_iso _ _ _ _ p ct.W ct.hp ct.hW _ _ ct.YY (GlobalTheory.LB.toMod h.choose)
    unfold At.IsInv At.Lb
    rw [dif_pos h]
    exact hv.of_iso e.symm
  · haveI := noetherianSpace ct.hp.ne_zero ct.hW Z
    exact finite_maximal (F := {x : Z.X | ¬ Z.inQ x}) (by
      rw [setOf_not_inQ ct.hp ct.hW]; exact Z.genO.2.isClosed_compl)
  · haveI := noetherianSpace ct.hp.ne_zero ct.hW Z
    exact nonempty_maximal (F := {x : Z.X | ¬ Z.inQ x}) (by
      rw [setOf_not_inQ ct.hp ct.hW]; exact Z.genO.2.isClosed_compl) (by
      rw [setOf_not_inQ ct.hp ct.hW]; exact nonempty_special h1 ct.hp ct.hW Z)
  · intro Z y c c' hc a
    have e : c' = A.H.bar c := by
      apply RingOfIntegers.ext
      rw [hc, A.H.bar_eq]
      apply D.host.φ₀.injective
      rw [NumberField.IsCMField.complexEmbedding_complexConj, Formalism.HC.HostAx.conjE_apply]
    subst e
    rfl
end GlobalTheory.LocM.SharedLaws

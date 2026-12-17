-- Prove2me | solution 1 for GlobalTheory.LevPin.nonempty_equiv_classes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:04:11.105512+00:00
-- url     : https://prove2.me/submissions/436a4fb8-5f03-40b1-a7c6-1b5bb225b91e

import Mathlib
import Definitions.hex_61.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormsOver
import Definitions.hex_04.hex_c4.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTiedP
import Definitions.hex_fa.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VarietyWithModels
import Definitions.hex_5a.hex_af.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordProportionality_1c657ce3df292e7e
import Definitions.hex_f8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivComp
import Definitions.hex_90.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniformisationDictionaryCharacterLaws
import Definitions.hex_88.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsComponentLatticeMarkingAdelic
import Definitions.hex_c0.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MarkingComponentUniqueFrameUniqueArithmeticGroup
import Definitions.hex_03.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DictIsUnifOfMarkingRuleDictionary
import Definitions.hex_43.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MarkingRuleTranslateStable
import Definitions.hex_77.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemLevelKOfSameMarkAndFrame
import Definitions.hex_02.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemberDictionaryFramesOrthonormalUnit
import Definitions.hex_0b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPrincipalLevelSubgroupOpen
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemStabGLAdeleIff
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_c1.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyEquivClassSet
import Theorems.hex_aa.hex_ee.Thm_GlobalTheory_LevPin_exists_of_mark
import Theorems.hex_57.hex_70.Thm_GlobalTheory_LevPin_nonempty_equiv_classSet
import Theorems.hex_3b.hex_4f.Thm_GlobalTheory_LevPin_finitePart_eq_one_iff
import Theorems.hex_29.hex_de.Thm_GlobalTheory_LevPin_exists_finP
import Theorems.hex_9d.hex_e4.Thm_GlobalTheory_LevPin_map_finiteProjection_rat
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_1c.hex_ca.Thm_GlobalTheory_Member_dictIsUnif_of_isDict
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_58.hex_24.Thm_GlobalTheory_ShFam_Amb_cm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.TrueGeo GlobalTheory.ShFam Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Member
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.LevPin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.Mass Formalism.IndefR.Lev Formalism.L2.DIV
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
  {σ : c.F →+* ℂ} {V : HSp D} {r : ℕ}
namespace GlobalTheory.LevPin
theorem _root_.solution (C : Ctx Xo c σ V r) (hC : C.OK) (dict : GA D V → Σ k, Frame (C.M.X k).Ψ r)
    (hd : C.IsDict dict) {Kf : Subgroup (GA D V)} (hK : IsLevelK V l.M Kf)
    (K : Subgroup (UA D.sp.cm V.gram))
    (hKK : ∀ x ∈ Kf, finP V x ∈ K) (hKK' : ∀ x ∈ K, ∃ y ∈ Kf, finP V y = x) :
    Nonempty (Fin C.F.n ≃ Formalism.UG.ClassSet (UQ D.sp.cm V.gram) K) := by
  have hU := dictIsUnif_of_isDict D H Dw l Xo c σ V r C hC dict hd Kf hK
  obtain ⟨d1, d2, ⟨x0, -, d3⟩, -, -, -⟩ := hU
  refine nonempty_equiv_classSet (finP V) _ K (GQ V) Kf (GinfC V) (fun x => ?_) (map_finiteProjection_rat V)
    (finitePart_eq_one_iff V) hKK hKK' (fun h => (dict h).1) (fun k => ?_) ?_ ?_
  · obtain ⟨h, -, e⟩ := exists_finP V x
    exact ⟨h, e⟩
  · obtain ⟨h, e⟩ := hd.2 k
    exact ⟨h, congrArg Sigma.fst e⟩
  · rintro h _ ⟨δ, hδ, u, hu, κ, hκ, rfl⟩
    obtain ⟨_, -, e3⟩ := d2 κ hκ (δ * h * u)
    obtain ⟨_, -, e2⟩ := d3 (δ * h) u hu
    obtain ⟨_, -, e1⟩ := d1 δ hδ h
    have a3 : (dict (δ * h * u * κ)).1 = (dict (δ * h * u)).1 := by rw [e3]
    have a2 : (dict (δ * h * u)).1 = (dict (δ * h)).1 := by rw [e2]
    have a1 : (dict (δ * h)).1 = (dict h).1 := by rw [e1]
    exact a3.trans (a2.trans a1)
  · intro h h' e
    obtain ⟨γ, hm, -⟩ := hd.1 h
    obtain ⟨γ', hm', -⟩ := hd.1 h'
    have e' : (dict h).1 = (dict h').1 := e
    rw [e'] at hm
    exact exists_of_mark C hC hK hm hm'
end GlobalTheory.LevPin

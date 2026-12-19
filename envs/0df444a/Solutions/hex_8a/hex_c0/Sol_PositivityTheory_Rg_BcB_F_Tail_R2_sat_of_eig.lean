-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Tail.R2.sat_of_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T01:41:12.667086+00:00
-- url     : https://prove2.me/submissions/a5eb51c4-dfd3-47dd-9978-653f004163c4

import Definitions.hex_0d.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_JoinType
import Definitions.hex_85.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_CosetCount
import Definitions.hex_63.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_ExpToSat
import Definitions.hex_ab.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriTraceOfBorelCasselman
import Definitions.hex_f4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantOrbit
import Definitions.hex_99.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeEigenFiniteStatement
import Definitions.hex_94.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorHeckeStatement
import Definitions.hex_2a.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorEigenStatement
import Definitions.hex_f9.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorEigenRealStatement
import Definitions.hex_04.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionFixedStatement
import Definitions.hex_2e.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubEigenTailHeckeStatement
import Definitions.hex_e8.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetCountTailStatement
import Definitions.hex_46.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusExponentTailStatement
import Definitions.hex_fb.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardBlocksExponentStatement
import Definitions.hex_b9.hex_2f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_LeOfAddNegOne
import Definitions.hex_ac.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExponentToSaturationStatement
import Definitions.hex_ad.hex_48.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_RExpRead
import Theorems.hex_82.hex_50.Thm_PositivityTheory_Rg_BcB_F_Tail_R2_gap_iff
import Theorems.hex_56.hex_14.Thm_PositivityTheory_Rg_BcB_F_Tail_R2_dcos_eq
import Theorems.hex_34.hex_f4.Thm_PositivityTheory_Rg_BcB_F_Tail_R2_smul_cancel
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_5c.hex_f4.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IwahoriDoubleCosets_deltaB_pos
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_7f.hex_42.Thm_GlobalTheory_IwahoriInj_iwahoriProj_injective
import Theorems.hex_5c.hex_8f.Thm_GlobalTheory_IwahoriTraceProof_dominantContracts
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_OneFunctional_Iso_symm
import Theorems.hex_7e.hex_eb.Thm_GlobalTheory_OneFunctional_Iso_trans
import Theorems.hex_b7.hex_75.Thm_GlobalTheory_ProdReorder_Commutes_symm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_d4.hex_88.Thm_GlobalTheory_SmGL_isSmooth_parInd
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_29.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_Refines_trans
import Theorems.hex_66.hex_22.Thm_PositivityTheory_RgGu_NR_Sig_mk_smul
import Theorems.hex_ef.hex_e3.Thm_PositivityTheory_RgGu_SRC_StageC_Emb_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option synthInstance.maxHeartbeats 200000
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Tail
open PositivityTheory.Rg.BcB.F.Tail.R2
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
set_option maxHeartbeats 1000000
namespace PositivityTheory.Rg.BcB.F.Tail.R2
theorem _root_.solution (hSub : PExp.SubEig) (hCC0 : PExp.CosetCount) (hTE : PExp.TorusExp) (hDl : PExp.DlBridge)
    (hES : PExp.ExpToSat) {m : ℕ} (P : Pre E m) (w : Pl E) (ϖ : (w.adicCompletion E)ˣ)
    (hϖ : ordL (ϖ : w.adicCompletion E) = 1) (ξ : Fin m → ℂˣ) (hm : N3.Mono ξ) (u : _)
    (hu : u ∈ fixed (prodAt P w) (iwGL m w)) (hu0 : u ≠ 0) (c : ℂ)
    (heig : ∀ x, Gap x → hkG (prodAt P w) (iwGL m w) (dcos m w (tdiag ϖ x)) u = (c * (dl w x * pw ξ x)) • u) :
    P.Sat w (Finset.univ.val.map ξ) := by
  have hD := hDl E w ϖ hϖ
  have hcon : ∀ x : Fin m → ℤ, Gap x → GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets.Contracts (fun i => ϖ ^ x i) := fun x hx =>
    GlobalTheory.IwahoriTraceProof.dominantContracts ϖ hD.1 x ((gap_iff x).1 hx).antitone
  have hCC := fun x hx => hCC0 (w.adicCompletion E) m _ (hcon x hx)
  obtain ⟨P', hsub, u', hu', hu0', heig'⟩ := hSub (GLw m w) _ (prodAt P w) (GlobalTheory.SmGL.isSmooth_parInd _ _)
    (iwGL m w) {x : Fin m → ℤ // Gap x} (fun x => GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets.cosetInd (fun i => ϖ ^ x.1 i))
    (fun x => c * (dl w x.1 * pw ξ x.1)) (fun x => (hCC x.1 x.2).1) u hu hu0
    (fun x => by rw [← dcos_eq]; exact heig x.1 x.2)
  obtain ⟨y, hy⟩ : ∃ y : Jacquet P'.ρ (GlobalTheory.SmGL.unipB (w.adicCompletion E) (Fin m)), y = Submodule.Quotient.mk u' :=
    ⟨_, rfl⟩
  have hinj := GlobalTheory.IwahoriInj.iwahoriProj_injective (w.adicCompletion E) (Fin m) P'.V P'.ρ P'.smooth
  have hy0 : y ≠ 0 := by
    intro h0
    rw [hy] at h0
    have : GlobalTheory.SmGL.iwahoriProj P'.ρ ⟨u', hu'⟩ = 0 := Subtype.ext h0
    exact hu0' (congrArg Subtype.val (hinj (this.trans (map_zero _).symm)))
  have hyfix : y ∈ fixed (GlobalTheory.SmGL.jacBU P'.ρ) (GlobalTheory.SmGL.torusO (w.adicCompletion E) (Fin m)) :=
    hy ▸ (GlobalTheory.SmGL.iwahoriProj P'.ρ ⟨u', hu'⟩).2
  have hstep : ∀ x : Fin m → ℤ, StrictAnti x → GlobalTheory.SmGL.jacBU P'.ρ (fun i => ϖ ^ x i) y =
      (c * (∏ i, ((ξ i ^ x i : ℂˣ) : ℂ)) * (GlobalTheory.SmGL.deltaHalf (w.adicCompletion E) (fun _ : Fin m => Unit)
        (GlobalTheory.SmGL.leviTorus (w.adicCompletion E) (Fin m) fun i => ϖ ^ x i) : ℂ)) • y := by
    intro x hx
    have hg : Gap x := (gap_iff x).2 hx
    have h1 := (hCC x hg).2 P'.V P'.ρ u' hu'
    have h1' : PExp.hkS P'.ρ (GlobalTheory.SmGL.iwahori (w.adicCompletion E) (Fin m))
        (GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets.cosetInd fun i => ϖ ^ x i) u' = (c * (dl w x * pw ξ x)) • u' := heig' ⟨x, hg⟩
    rw [h1', Submodule.Quotient.mk_smul, ← hy] at h1
    have hne : ((((GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets.deltaB (fun i => ϖ ^ x i))⁻¹ : ℝ) : ℂ)) ≠ 0 := by
      exact_mod_cast (inv_pos.2 (GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets.deltaB_pos (fun i => ϖ ^ x i))).ne'
    exact smul_cancel hne (hD.2 m x).symm h1
  have hall := hTE (w.adicCompletion E) m P'.V P'.ρ ϖ hD.1 ξ c y hy0 hyfix hstep
  obtain ⟨hsph, b, hb, hsum⟩ := hES E w P.c m P.N P.h (fun i => P.σ i w) P' ξ hsub hm ⟨y, hy0, hall⟩
  exact ⟨b, fun i => ⟨hsph i, hb i⟩, hsum⟩
end PositivityTheory.Rg.BcB.F.Tail.R2

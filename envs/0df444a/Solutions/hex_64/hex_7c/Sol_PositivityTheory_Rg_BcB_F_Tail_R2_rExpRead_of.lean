-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Tail.R2.rExpRead_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T01:50:00.441546+00:00
-- url     : https://prove2.me/submissions/d37a37d2-305e-4fac-a1d0-6c2776d93c52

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
import Theorems.hex_2e.hex_63.Thm_PositivityTheory_Rg_BcB_F_Tail_R2_gap_neg
import Theorems.hex_56.hex_14.Thm_PositivityTheory_Rg_BcB_F_Tail_R2_dcos_eq
import Theorems.hex_d9.hex_fc.Thm_PositivityTheory_Rg_BcB_F_Tail_R2_dcos_right
import Theorems.hex_8a.hex_c0.Thm_PositivityTheory_Rg_BcB_F_Tail_R2_sat_of_eig
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_5c.hex_f4.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IwahoriDoubleCosets_deltaB_pos
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_5c.hex_8f.Thm_GlobalTheory_IwahoriTraceProof_dominantContracts
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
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
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_62.hex_45.Thm_GroundTheory_Automorphic_Parabolic_HasCentralChar_ne_zero
import Theorems.hex_29.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_Refines_trans
import Theorems.hex_ef.hex_e3.Thm_PositivityTheory_RgGu_SRC_StageC_Emb_trans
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
theorem _root_.solution (h0 : PExp.HkEFin) (h1 : PExp.TensHk) (h2 : PExp.TensEig) (h3 : PExp.TensEigR)
    (h4 : PExp.ContrFix) (hSub : PExp.SubEig) (hCC0 : PExp.CosetCount) (hTE : PExp.TorusExp) (hDl : PExp.DlBridge)
    (hES : PExp.ExpToSat) : RExpRead := by
  intro _ E _ _ _ a b Pa Pb w ϖ ξa ξb hϖ hma hmb hJ
  obtain ⟨v, hv, hv0, heig⟩ := hJ
  have hD := hDl E w ϖ hϖ
  have hcon : ∀ {m : ℕ} (x : Fin m → ℤ), Gap x → GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets.Contracts (fun i => ϖ ^ x i) := fun x hx =>
    GlobalTheory.IwahoriTraceProof.dominantContracts ϖ hD.1 x ((gap_iff x).1 hx).antitone
  have hfin : ∀ {m : ℕ} (x : Fin m → ℤ), Gap x → {q : GLw m w ⧸ iwGL m w | dcos m w (tdiag ϖ x) q.out ≠ 0}.Finite :=
    fun x hx => by
      rw [dcos_eq]
      exact (hCC0 (w.adicCompletion E) _ _ (hcon x hx)).1
  have hdl : ∀ {m : ℕ} (x : Fin m → ℤ) (ξ : Fin m → ℂˣ), dl w x * pw ξ x ≠ 0 := fun {m} x ξ => by
    refine mul_ne_zero ?_ ?_
    · rw [show dl w x = _ from (hD.2 m x).symm]
      refine mul_ne_zero ?_ (Units.ne_zero _)
      exact_mod_cast (inv_pos.2 (GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets.deltaB_pos _)).ne'
    · exact Finset.prod_ne_zero_iff.2 fun i _ => Units.ne_zero _
  let A : {x : Fin a → ℤ // Gap x} → Module.End ℂ _ := fun x =>
    PExp.hkE (prodAt Pa w) (iwGL a w) (dcos a w (tdiag ϖ x.1))
  let B : {y : Fin b → ℤ // Gap y} → Module.End ℂ _ := fun y =>
    PExp.hkE (prodAt Pb w) (iwGL b w) (dcos b w (tdiag ϖ y.1))
  have hT : ∀ x y, TensorProduct.map (A x) (B y) v =
      ((dl w x.1 * pw ξa x.1) * (dl w y.1 * pw ξb y.1)) • v := by
    intro x y
    exact (h1 _ _ _ _ (prodAt Pa w) (prodAt Pb w) (iwGL a w) (iwGL b w) _ _
      (fun g i hi => dcos_right a w _ g i hi) (fun g i hi => dcos_right b w _ g i hi) (hfin x.1 x.2) (hfin y.1 y.2)
      v hv).symm.trans (heig x.1 y.1 x.2 y.2)
  have hA : ∀ {m : ℕ} (P : Pre E m) (x : Fin m → ℤ), Gap x → ∀ z,
      PExp.hkE (prodAt P w) (iwGL m w) (dcos m w (tdiag ϖ x)) z = hkG (prodAt P w) (iwGL m w) (dcos m w (tdiag ϖ x)) z :=
    fun P x hx z => h0 _ _ (prodAt P w) _ _ (hfin x hx) z
  constructor
  · obtain ⟨l, c, hc, hu0, hAu⟩ := h2 _ _ _ _ A B (fun x => dl w x.1 * pw ξa x.1)
      (fun y => dl w y.1 * pw ξb y.1) v hv0 ⟨⟨_, gap_neg b⟩⟩ (fun x => hdl x.1 ξa) (fun y => hdl y.1 ξb) hT
    refine sat_of_eig hSub hCC0 hTE hDl hES Pa w ϖ hϖ ξa hma _ ((h4 _ _ _ _ (prodAt Pa w) (prodAt Pb w) (iwGL a w) (iwGL b w) v hv).1 l)
      hu0 c fun x hx => ?_
    exact (hA Pa x hx _).symm.trans (hAu ⟨x, hx⟩)
  · obtain ⟨l, c, hc, hu0, hBu⟩ := h3 _ _ _ _ A B (fun x => dl w x.1 * pw ξa x.1)
      (fun y => dl w y.1 * pw ξb y.1) v hv0 ⟨⟨_, gap_neg a⟩⟩ (fun x => hdl x.1 ξa) (fun y => hdl y.1 ξb) hT
    refine sat_of_eig hSub hCC0 hTE hDl hES Pb w ϖ hϖ ξb hmb _ ((h4 _ _ _ _ (prodAt Pa w) (prodAt Pb w) (iwGL a w) (iwGL b w) v hv).2 l)
      hu0 c fun y hy => ?_
    exact (hA Pb y hy _).symm.trans (hBu ⟨y, hy⟩)
end PositivityTheory.Rg.BcB.F.Tail.R2

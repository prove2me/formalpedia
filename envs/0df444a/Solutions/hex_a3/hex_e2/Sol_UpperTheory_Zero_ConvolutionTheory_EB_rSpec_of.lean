-- Prove2me | solution 1 for UpperTheory.Zero.ConvolutionTheory.EB.rSpec_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T01:41:48.161988+00:00
-- url     : https://prove2.me/submissions/b0e83999-539f-4316-8ebe-aeaafc308d38

import Definitions.hex_38.hex_86.Def_Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_CuspReadPTrue
import Definitions.hex_7a.hex_bb.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_GrowthOut
import Definitions.hex_fc.hex_1b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfFiniteInputs
import Definitions.hex_0a.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_ImportsAlt
import Definitions.hex_3d.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NontrivialInfinitePlaceOfUnramifiedStatement
import Definitions.hex_9b.hex_8e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_REndoOf
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_33.hex_58.Thm_Formalism_FourierDecayAlt_P_ClosureOperators_gen
import Theorems.hex_bf.hex_c2.Thm_Formalism_FourierDecayAlt_P_G9_gen
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_a3.hex_17.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_blk
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_a9.hex_18.Thm_Formalism_MainNotions_S_TieN_JtOrbOKN_ok
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_4c.hex_6d.Thm_GlobalTheory_CompanionTheory_CptSobProof_Van_rw
import Theorems.hex_9a.hex_ec.Thm_GlobalTheory_CompanionTheory_WedgeMinor_mulF
import Theorems.hex_ce.hex_e1.Thm_GlobalTheory_Core_Rk_TrueD_elim
import Theorems.hex_fe.hex_80.Thm_GlobalTheory_Dec_GelfSepProof_gen
import Theorems.hex_eb.hex_fa.Thm_GlobalTheory_Doubling_HasIwasawa_arch
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_22.hex_fa.Thm_GlobalTheory_NonGenericCompare_Match_hS
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_f3.hex_fe.Thm_GlobalTheory_UnitaryTransvection_gen
import Theorems.hex_cd.hex_f2.Thm_PositivityTheory_Rg_BcB_D1_mulF
import Theorems.hex_4d.hex_95.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_CB_c_nonneg
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.Desc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf TypeB TypeH)
open UpperTheory.V.Z.Tf.GlobalTraceComparison
open UpperTheory.V.Af.Bc (cPl)
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
open UpperTheory UpperTheory.Zero UpperTheory.Zero.ConvolutionTheory UpperTheory.Zero.ConvolutionTheory.EB
attribute [local instance] borelG borelF borelA borelH
namespace UpperTheory.Zero.ConvolutionTheory.EB
theorem _root_.solution (h1 : PeakRun) (h2 : GenSt) (h3 : PtOk) (h4 : HkMul) (h5 : RepAlg) (h6 : PositionTest) : RSpec := by
  intro P hR E _ _ _ a b l₁ l₂ D A S Z L hS hZ X hX hXc Q _ hK hg
  obtain ⟨W, hW, hR⟩ := hR E a b l₁ l₂
  obtain ⟨J, hJ, D₁, D₂, B₁, B₂, a1, a2, a3⟩ := hR D A S Z L hS hZ X hX hXc
  obtain ⟨g, hg1, hg2⟩ := hg W hW
  refine ⟨J, hJ, D₁, D₂, B₁, B₂, a1, a2, fun T e₁ e₂ ρ hT hd hρ hv => ?_⟩
  obtain ⟨hG, hC⟩ := h2 E a b l₁ l₂ D A S Z L hS hZ T e₁ e₂
  obtain ⟨p1, p2, -, p4, -⟩ := h3 E a b l₁ l₂ D A
  obtain ⟨-, m2, m3, -, -, m6, -⟩ := h4 E a b l₁ l₂ D A S Z L hS hZ
  obtain ⟨-, r2, -, r4⟩ := h5 E A.blk (chi l₁) (chi l₂)
  obtain ⟨V, R, hR0, hV, hn⟩ := h1 E A.blk Q (chi l₁) (chi l₂) (Gam a b S Z) (A.gen S L T e₁ e₂) Gam.arch (.inl ())
    (.inr (.inr (.inr ()))) g ρ hG hK hg1 p1 p2 trivial (p4 _)
    (fun γ hγ => by rcases γ with _ | _ | _ <;> first | rfl | exact hγ.elim) m2 m3 hρ
    (fun s hs hr => by
      obtain ⟨j, hj⟩ := a3 T e₁ e₂ g s hT hd hg2 hs hr
      rw [hj]
      exact hv j)
  have hx := hG.ok (.inr (.inr (.inr ())))
  have h := r4 _ _ _ _ _ _ _ _ (r2 _ hx) hV
  have e1 : mulF A.blk.ν (A.gen S L T e₁ e₂ (.inr (.inr (.inr ())))).ψ (A.gen S L T e₁ e₂ (.inl ())).ψ = A.hk S L T e₁ e₂ :=
    (m6 T L.ln e₁ e₂ (h6 E a b S Z L hZ).1).2.1
  have e2 : (A.gen S L T e₁ e₂ (.inr (.inr (.inr ())))).val (chi l₁) (chi l₂) = 1 := p4 _
  rw [e1, e2, one_mul] at h
  exact ⟨_, _, add_nonneg (add_nonneg (le_max_of_le_left hx.T) hR0) A.c_nonneg, h, hn⟩
end UpperTheory.Zero.ConvolutionTheory.EB

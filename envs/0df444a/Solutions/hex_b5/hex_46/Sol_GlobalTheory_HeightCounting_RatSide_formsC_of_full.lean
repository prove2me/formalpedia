-- Prove2me | solution 1 for GlobalTheory.HeightCounting.RatSide.formsC_of_full
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T09:42:44.925176+00:00
-- url     : https://prove2.me/submissions/04ebcfb3-e88d-4904-896e-9f2956487ddd

import Mathlib
import Definitions.hex_4f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowSetFinite
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitOffDetection
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_HkSupSizedOfHkSup
import Definitions.hex_aa.hex_d7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckeValueIntegrality
import Definitions.hex_33.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCuspFormsFullLattice
import Definitions.hex_77.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormsCAtState
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d1.hex_0a.Thm_GlobalTheory_Ex_ThetaDescent_finite_range
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_7c.hex_cc.Thm_GlobalTheory_FiniteClasses_finite_range
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_WeilDeligne_IsSmooth_finite_range
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2 Formalism.L2.Host Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.RecTie Formalism.IndefR.NX Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.HeightCounting.RatSide
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.RatSide
namespace GlobalTheory.HeightCounting.RatSide
theorem _root_.solution {D : D7} (S : RatDat D.ntw)
    (h : ∀ j, 1 ≤ j → j ≤ D.R.m → (S.A j).IsKsForm ∧ (S.A j).MKFull) : FormsC S := by
  intro j h1 h2
  obtain ⟨hK, hM⟩ := h j h1 h2
  refine ⟨hK, ?_, ?_⟩
  · obtain ⟨n, b, -, -, hsp, -, -⟩ := hK
    show FiniteDimensional S.Ks ↥(S.A j).WK
    rw [← hsp]
    exact FiniteDimensional.span_of_finite S.Ks (Set.finite_range b)
  · obtain ⟨T, hT⟩ := hM.1
    refine ⟨T, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · rw [← hT]; exact Submodule.subset_span hx
    · exact ⟨hx.fst, by rw [hT]; exact hx⟩
    · rw [← hM.2] at hx
      refine Submodule.span_le.2 (fun y hy => ?_) hx
      have hy' : y ∈ Submodule.span (𝓞 S.Ks) (T : Set (S.WL j)) := by rw [hT]; exact hy
      exact Submodule.span_le_restrictScalars (𝓞 S.Ks) S.Ks _ hy'
end GlobalTheory.HeightCounting.RatSide

-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Op.adjOk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:12:36.932719+00:00
-- url     : https://prove2.me/submissions/7ad7515f-2c90-4c76-9e47-e9b8a2ded27d

import Definitions.hex_21.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_GlobalTheory
import Definitions.hex_7c.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_LogSizeInv
import Theorems.hex_b6.hex_cf.Thm_PositivityTheory_Rg_BcB_F_Op_logSize_inv
import Theorems.hex_db.hex_99.Thm_PositivityTheory_Rg_BcB_F_Op_adjVal_spec
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f9.hex_69.Thm_GlobalTheory_FockCompare_ThetaCont_continuous_conj
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_df.hex_3e.Thm_GlobalTheory_OpTrace_IsTraceClass_comp_left
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_af.hex_04.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_comp_left
import Theorems.hex_31.hex_1d.Thm_GroundTheory_Automorphic_IsTraceClass_comp_left
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
attribute [local instance] borelG borelF borelH
open PositivityTheory.Rg.BcB.F.Op
attribute [local instance] bsG bsF
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable (B : Block E)
namespace PositivityTheory.Rg.BcB.F.Op
theorem _root_.solution (h2 : MultAlg) (t : PT B) (ht : t.Ok) : t.adj.Ok := by
  haveI := B.ha; haveI := B.hb
  refine ⟨ht.T, ht.r, fun v => (adjVal_spec h2 B.μa t.ka t.va t.T v (ht.ka v)).1,
    fun v => (adjVal_spec h2 B.μb t.kb t.vb t.T v (ht.kb v)).1, fun x y => ⟨?_, ?_⟩, ?_⟩
  · exact Complex.continuous_conj.comp ((ht.ψ y x).1.comp continuous_inv)
  · exact ((ht.ψ y x).2.comp_homeomorph (Homeomorph.inv _)).comp_left (g := starRingEnd ℂ) (map_zero _)
  · intro x y g hg
    have hg' : t.ψ y x g⁻¹ ≠ 0 := fun h0 => hg (by show starRingEnd ℂ (t.ψ y x g⁻¹) = 0; rw [h0, map_zero])
    have s := ht.size y x g⁻¹ hg'
    rw [Prod.fst_inv, Prod.snd_inv, map_inv, map_inv, logSize_inv, logSize_inv] at s
    exact s
end PositivityTheory.Rg.BcB.F.Op

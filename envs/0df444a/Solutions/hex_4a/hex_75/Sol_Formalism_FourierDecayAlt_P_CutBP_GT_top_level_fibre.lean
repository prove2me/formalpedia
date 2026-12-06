-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.GT.top_level_fibre
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:45:11.384185+00:00
-- url     : https://prove2.me/submissions/76fe4c0a-ed14-41db-a97a-cd06886a4b34

import Definitions.hex_74.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermTop
import Definitions.hex_d0.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralBoundOfParts
import Definitions.hex_d6.hex_e8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermTopC
import Theorems.hex_28.hex_10.Thm_Formalism_FourierDecayAlt_P_CutBP_GT_np_top_two
import Theorems.hex_55.hex_e8.Thm_Formalism_FourierDecayAlt_P_PBASM_waveG_zero_eq_self
import Theorems.hex_f2.hex_dd.Thm_Formalism_FourierDecayAlt_P_PBL_ae_ne_zero_complex
import Theorems.hex_9d.hex_7b.Thm_Formalism_FourierDecayAlt_P_TBBx5_li_np
import Theorems.hex_fb.hex_3b.Thm_Formalism_FourierDecayAlt_P_TBBx5_wv_nPt
import Theorems.hex_bd.hex_76.Thm_Formalism_FourierDecayAlt_P_head_top
import Theorems.hex_a0.hex_07.Thm_Formalism_FourierDecayAlt_P_radial_head
import Theorems.hex_61.hex_62.Thm_Formalism_FourierDecayAlt_P_standard_pairing_of_heads
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.GT
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open Classical
theorem solution : FibreTop := by
  intro hA Wp Wq _ _ _ _ _ _ P p nn F w Cb hCb hF hw a a' ha ha'
  have hPS : KB.PStd := Formalism.FourierDecayAlt.P.standard_pairing_of_heads Formalism.FourierDecayAlt.P.radial_head Formalism.FourierDecayAlt.P.head_top
  set A := C.nAux P.k P.r 0 (fun _ _ => 1) 1 a with hAdef
  set A' := C.nAux P.k P.r 0 (fun _ _ => 1) 1 a' with hA'def
  set κ : ℝ := √A * √A' / TBB.normC nn w with hκ
  constructor
  · obtain ⟨φ, -, hφi, hφ, -⟩ := hPS hA Wp Wq P p F P.r le_rfl w a a ha ha Cb hCb hF hw
    refine (hφi.const_mul ((√A * √A / TBB.normC nn w : ℝ) : ℂ)).congr ?_
    filter_upwards [PBL.ae_ne_zero_complex] with c hc
    rw [← np_top_two p nn F a a ha ha w c, hφ c hc]
  · obtain ⟨φ, -, -, hφ, hφs⟩ := hPS hA Wp Wq P p F P.r le_rfl w a a' ha ha' Cb hCb hF hw
    have h0 := hφs 0
    simp only [PBASM.waveG_zero_eq_self] at h0
    have hf0 : ∀ c : ℂ, P5.fsv 0 c = 1 := fun c => by simp [P5.fsv]
    simp only [hf0, one_mul] at h0
    rw [TBBx5.li_np p nn F P.r le_rfl w a a' ha ha', TBBx5.wv_nPt p P.r le_rfl a ha,
      TBBx5.wv_nPt p P.r le_rfl a' ha', ← h0, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [PBL.ae_ne_zero_complex] with c hc
    rw [← np_top_two p nn F a a' ha ha' w c, hφ c hc]

-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBPEq.place_swap_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:54:05.958354+00:00
-- url     : https://prove2.me/submissions/14192694-82af-4bb7-a359-ad70ab87aa27

import Definitions.hex_43.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShiftAtRExistsEq
import Definitions.hex_30.hex_ac.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsPlaceWithVectors
import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_f5.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QNFAsm
import Definitions.hex_1e.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PlaceSwapExists
import Theorems.hex_4a.hex_53.Thm_Formalism_FourierDecayAlt_P_Dx2_Tower_towerExists
import Theorems.hex_de.hex_a7.Thm_Formalism_FourierDecayAlt_P_HaarMassHermitianCurvature_frameVec_facts
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_c6.hex_13.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_X0
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_da.hex_c0.Thm_Formalism_FourierDecayAlt_P_actual_operators_exist
import Theorems.hex_b6.hex_49.Thm_Formalism_FourierDecayAlt_P_level_start_actual
import Theorems.hex_03.hex_68.Thm_Formalism_FourierDecayAlt_P_top_lift_exists
import Theorems.hex_45.hex_34.Thm_Formalism_FourierDecayAlt_P_type_projectors_exist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBPEq
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TBB Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP2 Matrix
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutBPEq
theorem _root_.solution : PlaceSwapExists := by
  intro P Wp Wq Wq' _ _ _ _ _ _ _ _ _ p u'' π'' l0 hty hok hl1 hl2
  let Bs : B.RealPlaceData P.k P.r Wp Wq' :=
    { p.T.base with
      π' := π''
      π'_rep := hty.2.1
      π'_unitary := hty.2.2.2.1
      π'_cont := hty.2.2.1 }
  have hN := p.hT 0 (Nat.zero_le _)
  obtain ⟨T', hTb, hTn⟩ := Dx2.Tower.towerExists P.k P.r Wp Wq' Bs hN.1 hN.2.1 hN.2.2
  have hPl : Q.IsPlace (shP P P.u u'') Bs.z Bs.z' Bs.π Bs.π' :=
    ⟨hok, p.hP.2.1, p.hP.2.2.1, p.hP.2.2.2.1, p.hP.2.2.2.2.1, p.hP.2.2.2.2.2.1, hty⟩
  obtain ⟨X⟩ := actual_operators_exist Wp Wq' (shP P P.u u'') Bs.z Bs.z' Bs.π Bs.π' hPl
  obtain ⟨X0, μ, L0, st0, hD0, -⟩ := p.hΘ
  obtain ⟨L, st, h1, h2, h3, h4, h5, h6⟩ :=
    level_start_actual Wp Wq' (shP P P.u u'') Bs.z Bs.z' Bs.π Bs.π' hPl X l0
  have hData : P5.IsData (shP P P.u u'') Bs.z Bs.z' Bs.π Bs.π' X μ L st l0 :=
    ⟨hPl, hD0.2.1, h1, h2, h3, h4, h5, h6⟩
  obtain ⟨Cb, -, hTL⟩ := top_lift_exists
  obtain ⟨Θ, hΘ, -⟩ := hTL Wp Wq' (shP P P.u u'') Bs X μ L st l0 hl1 hl2 hData
  have hfv := HaarMassHermitianCurvature.frameVec_facts p.T.base p.ν' p.m₀ p.hF
  obtain ⟨TP⟩ := type_projectors_exist Wp Wq' (shP P P.u u'') Bs.z Bs.z' Bs.π Bs.π'
    (p.m₀ *ᵥ p.ν') hPl hfv.1 hfv.2.1 hfv.2.2
  have hF : D.IsBaseFrame Bs p.ν' p.m₀ := p.hF
  refine ⟨⟨l0, T', p.ν', p.m₀, Θ, hTb ▸ TP, ⟨hl1, hl2, p.hl.2.2⟩, hTn, hTb ▸ hF, hTb ▸ hPl,
    hTb ▸ ⟨X, μ, L, st, hData, hΘ⟩⟩, ?_, ?_, rfl⟩
  · show T'.base.z = _ ∧ T'.base.z' = _ ∧ T'.base.π = _ ∧ T'.base.μW = _ ∧ T'.base.μN = _ ∧
      T'.base.μW' = _ ∧ p.ν' = _ ∧ p.m₀ = _
    rw [hTb]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · show T'.base.π' = π''
    rw [hTb]
end Formalism.FourierDecayAlt.P.CutBPEq

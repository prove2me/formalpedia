-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PTieH.levTransportHer_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:32:54.19654+00:00
-- url     : https://prove2.me/submissions/9510cdd1-2d67-4a6c-a295-5b5b5c677d1f

import Definitions.hex_66.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelTransport
import Definitions.hex_68.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermMulVecMulVec
import Definitions.hex_3e.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtieLevTransportHerOf
import Theorems.hex_1f.hex_aa.Thm_Formalism_FourierDecayAlt_P_PTieH_wordOK_tr
import Theorems.hex_84.hex_29.Thm_Formalism_FourierDecayAlt_P_PTieH_lev_ind_her
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_a4.hex_50.Thm_Formalism_FourierDecayAlt_P_PBH_arel_RRw
import Theorems.hex_1f.hex_0f.Thm_Formalism_FourierDecayAlt_P_PTieB_arel_bT
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_1f.hex_be.Thm_Formalism_FourierDecayAlt_P_exists_normalized_tower


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ENNReal NNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PTieH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P.PBH Formalism.FourierDecayAlt.P.PTieB Formalism.FourierDecayAlt.P.PTieL
namespace Formalism.FourierDecayAlt.P.PTieH
theorem _root_.solution (hJ : PTie.JFScale) (hS : PTie.SliceStepHer) : PTie.LevTransportHer := by
  intro Wp Wq _ _ _ _ _ _ P z z' π π' X μ L st l0 Bs hD hl1 hl2 hz hz' hπ hπ' i c hc
  obtain ⟨T, h1, h2, h3, h4, hN⟩ := Formalism.FourierDecayAlt.P.exists_normalized_tower P.k P.r Wp Wq Bs
  obtain ⟨κ0, hκ0⟩ := hJ P.k P.r Wp Wq Bs T.base h1.symm h2.symm h3.symm h4.symm
  have e1 : T.base.z = z := h1.trans hz
  have e2 : T.base.z' = z' := h2.trans hz'
  have e3 : T.base.π = π := h3.trans hπ
  have e4 : T.base.π' = π' := h4.trans hπ'
  subst e1 e2 e3 e4
  obtain ⟨Xi, μi, Li, sti, Ti, hDi, -, hform, hpair, hsite, hqq, -, hher⟩ :=
    lev_ind_her P T hN hD.1 X μ L st l0 hD hl1 hl2 Bs κ0 hκ0 hS c i.val (by omega) hc
  refine ⟨T.bs i, Xi, μi, Li, sti, Ti, hDi, ⟨hform, hpair, fun n hn Y => hqq n hn Y,
    fun S _ _ w => ⟨fun l => ?_, fun n hn => ?_, fun hw => wordOK_tr hD hDi hw⟩⟩, fun S _ _ => hher S⟩
  · obtain ⟨a1, a2, a3⟩ := hsite l
    exact arel_bT (σ := P5.site L ⟨l.val + i, by omega⟩) (σ' := P5.site Li l) a1 a2 a3 w
  · exact arel_RRw (fun Y => hqq n hn Y) w
end Formalism.FourierDecayAlt.P.PTieH

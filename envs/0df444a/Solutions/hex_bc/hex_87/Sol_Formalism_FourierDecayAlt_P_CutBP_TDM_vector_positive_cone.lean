-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.TDM.vector_positive_cone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T16:20:07.798776+00:00
-- url     : https://prove2.me/submissions/1d5ff322-b8d4-42d7-b439-456ef9d1e361

import Definitions.hex_e9.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopFormTDM
import Definitions.hex_b4.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopFormTDMVV
import Theorems.hex_09.hex_1b.Thm_Formalism_FourierDecayAlt_P_CutBP_TDM_orbJ_congr_gpos
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_8f.hex_b5.Thm_Formalism_FourierDecayAlt_P_ptG_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.TDM
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutBP.TDM
theorem _root_.solution : VecVGPos := by
  intro Wp Wq _ _ _ _ _ _ P p Y Y' hYY a
  unfold KB.Pl.V D.vecV
  by_cases h : D.IsLocPt a (P.r + 1) ∧
      0 < D.ptG (Tz P.k P.r p.T.base.z * Tz P.k P.r p.T.base.z') P.r a
  · rw [dif_pos h, dif_pos h]
    by_cases h' : ∃ γ ∈ B.GV P.k P.r, Zhat P.k P.r p.T.base.z p.T.base.z' γ = D.ptMatN a (P.r + 1) ∧
        D.IsDFrame p.T.base p.ν' p.m₀ γ
    · rw [dif_pos h', dif_pos h']
      obtain ⟨hγ, hZ, -⟩ := h'.choose_spec
      have hpos : 0 < Gf P.k P.r p.T.base.z p.T.base.z' h'.choose := by
        rw [← Formalism.FourierDecayAlt.P.ptG_spec P.k P.r _ _ a _ h.1 hZ]; exact h.2
      exact orbJ_congr_gpos p.T.base hγ hpos _ Y Y' hYY
    · rw [dif_neg h', dif_neg h']
  · rw [dif_neg h, dif_neg h]
end Formalism.FourierDecayAlt.P.CutBP.TDM

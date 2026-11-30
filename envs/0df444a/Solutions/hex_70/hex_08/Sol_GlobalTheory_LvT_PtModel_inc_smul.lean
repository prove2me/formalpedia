-- Prove2me | solution 1 for GlobalTheory.LvT.PtModel.inc_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:51:10.464672+00:00
-- url     : https://prove2.me/submissions/7e167588-3b8d-4032-a279-957876691f3f

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_6b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimeIncidenceFiniteFibresStable
import Theorems.hex_b3.hex_28.Thm_GlobalTheory_LvT_LocF_incf_act_unique
import Theorems.hex_b5.hex_86.Thm_GlobalTheory_LvT_LocF_incf_act_inc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT
open Formalism.BasicNotions Classical NumberField
namespace GlobalTheory.LvT
namespace PtModel
theorem _root_.solution {D : D7} {u : D.what₂.Word} {X : Ch D u} {i : ℕ} (M : PtModel X i) (v : X.A.vT)
    (g : M.G) (p p₁ : M.Pt) (h : M.Inc v p p₁) : M.Inc v (g • p) (g • p₁) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨M.smul_fst g _ _ h1, fun v' hv' => ?_,
    LocF.incf_act_inc (M.smul_snd g p v) (M.smul_snd g p₁ v) h3⟩
  have := M.smul_snd g p₁ v'
  rw [h2 v' hv'] at this
  exact LocF.incf_act_unique this (M.smul_snd g p v')
end PtModel
end GlobalTheory.LvT

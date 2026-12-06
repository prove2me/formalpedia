-- Prove2me | solution 1 for PositivityTheory.RL.derEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T20:45:47.391485+00:00
-- url     : https://prove2.me/submissions/3292767d-81af-4352-aa22-f4ca2c4f7c9b

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_7b.hex_ac.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_SchwartzDqTendsto
import Definitions.hex_e5.hex_0a.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_NormIterComp
import Definitions.hex_17.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_EvIHalfTrace
import Theorems.hex_4f.hex_e4.Thm_PositivityTheory_RL_Der_dop_apply
import Theorems.hex_ae.hex_cc.Thm_PositivityTheory_RL_Der_hl_deriv
import Theorems.hex_22.hex_97.Thm_PositivityTheory_RL_Der_dopL_apply
import Theorems.hex_6a.hex_2f.Thm_PositivityTheory_RL_Der_linForm_apply
import Theorems.hex_c2.hex_f1.Thm_PositivityTheory_RL_Der_schr_pure
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix SchwartzMap LineDeriv
open NumberField Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open PositivityTheory PositivityTheory.RL
open Der
namespace PositivityTheory.RL
theorem _root_.solution : GlobalTheory.RealLift.DerEx := by
  classical
  intro F E _ _ _ _ _ σ α β κ _ _ _ _ _ ψ JA JB d hψ
  refine ⟨fun u => dopL (fun i => evI F ((d.e u).1 i)) (linForm fun i => evI F ((d.e u).2 i)), fun u hu f => ⟨?_, fun x => ?_⟩⟩
  · have hab : ∀ s, evI F s = 0 → s • d.e u = 0 := fun s hs => by
      rw [← map_smul, hu s hs, map_zero]
    have ha : At (evI F) (d.e u).1 := fun s hs => congrArg Prod.fst (hab s hs)
    have hb : At (evI F) (d.e u).2 := fun s hs => congrArg Prod.snd (hab s hs)
    intro g hg l hl'
    obtain ⟨T, hT⟩ := hl' g hg
    obtain ⟨G, hG, hD⟩ := hl_deriv (fun i => evI F ((d.e u).1 i)) (linForm fun i => evI F ((d.e u).2 i)) f
    have e : (fun t => l (d.rho ψ (realAd F t • u) (pureA F f g))) = fun t => T (G t) := by
      funext t
      rw [← hT]
      congr 1
      show schr ψ (d.e (realAd F t • u)) _ = _
      rw [map_smul]
      refine (schr_pure hψ ha hb f g t).trans ?_
      congr 1
      funext x
      exact (hG t x).symm
    rw [e, hT, dopL_apply]
    exact hD T
  · rw [dopL_apply, dop_apply, linForm_apply]
    ring
end PositivityTheory.RL

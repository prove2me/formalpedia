-- Prove2me | solution 1 for PositivityTheory.RL.Up.Co.schr_P
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:03:28.148782+00:00
-- url     : https://prove2.me/submissions/e8ba7c91-1e9a-476f-9e20-32d46918cb9c

import Mathlib
import Definitions.hex_cf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAdelicAddCharLocalComponentNeOne
import Definitions.hex_82.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantAddChar
import Definitions.hex_75.hex_bb.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieB
import Definitions.hex_76.hex_c2.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieD
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Definitions.hex_00.hex_dc.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieE
import Theorems.hex_6a.hex_2f.Thm_PositivityTheory_RL_Der_linForm_apply
import Theorems.hex_c2.hex_f1.Thm_PositivityTheory_RL_Der_schr_pure
import Theorems.hex_c8.hex_51.Thm_PositivityTheory_RL_Up_Co_P_apply
import Theorems.hex_5d.hex_2c.Thm_PositivityTheory_RL_Up_Co_pPart_vec
import Theorems.hex_ea.hex_da.Thm_PositivityTheory_RL_Up_Co_qPart_vec
import Theorems.hex_31.hex_0c.Thm_PositivityTheory_RL_Up_realAd_one
import Theorems.hex_9f.hex_db.Thm_PositivityTheory_RL_Up_rhoS_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical RealInnerProductSpace Real SchwartzMap
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.RealWeil Complex
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Up
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
open PositivityTheory.RL.Up.Co
variable {l : Type} [Fintype l] (c : Co F κ l)
theorem solution {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) {w : (κ → AF F) × (κ → AF F)} (hw : At (evI F) w) (f : Sch l)
    (g : (κ → Af F) → ℂ) : schr ψ w (pureA F (c.P f) g) = pureA F (c.P (rhoS (c.vec w) f)) g := by
  have ha : At (evI F) w.1 := fun a ha => congrArg Prod.fst (hw a ha)
  have hb : At (evI F) w.2 := fun a ha => congrArg Prod.snd (hw a ha)
  have := Der.schr_pure hψ ha hb (c.P f) g 1
  rw [realAd_one ha, realAd_one hb] at this
  rw [this]
  congr 1
  funext x
  rw [P_apply, rhoS_apply, Der.hl, phase, real_inner_comm (qPart _), pPart_vec, qPart_vec, c.pair, c.pair, one_smul,
    P_apply, map_add, Der.linForm_apply, Der.linForm_apply]
  congr 2
  push_cast
  ring

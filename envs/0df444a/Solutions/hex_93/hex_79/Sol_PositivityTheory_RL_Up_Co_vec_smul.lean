-- Prove2me | solution 1 for PositivityTheory.RL.Up.Co.vec_smul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:42:16.251177+00:00
-- url     : https://prove2.me/submissions/08ee013b-8c3a-4bed-80e3-430a2b37dbdd

import Mathlib
import Definitions.hex_cf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAdelicAddCharLocalComponentNeOne
import Definitions.hex_82.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantAddChar
import Definitions.hex_75.hex_bb.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieB
import Definitions.hex_76.hex_c2.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieD
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Definitions.hex_00.hex_dc.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieE
import Theorems.hex_7f.hex_27.Thm_GlobalTheory_RealWeil_pPart_smul
import Theorems.hex_98.hex_30.Thm_GlobalTheory_RealWeil_qPart_smul
import Theorems.hex_1e.hex_a9.Thm_PositivityTheory_RL_Fock_evI_mul
import Theorems.hex_67.hex_64.Thm_PositivityTheory_RL_Fock_evI_realAd
import Theorems.hex_5d.hex_2c.Thm_PositivityTheory_RL_Up_Co_pPart_vec
import Theorems.hex_ea.hex_da.Thm_PositivityTheory_RL_Up_Co_qPart_vec
import Theorems.hex_78.hex_93.Thm_PositivityTheory_RL_Up_Co_vec_ext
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
theorem solution (t : ℝ) (w) : c.vec (realAd F t • w) = t • c.vec w := by
  have e : ∀ a : AF F, evI F (realAd F t * a) = t • evI F a := fun a => by
    rw [Fock.evI_mul, Fock.evI_realAd, Algebra.smul_def]
  refine vec_ext ?_ ?_
  · rw [pPart_smul, pPart_vec, pPart_vec, ← map_smul]
    exact congrArg c.e1 (funext fun i => e _)
  · rw [qPart_smul, qPart_vec, qPart_vec, ← map_smul]
    exact congrArg c.e2 (funext fun i => e _)

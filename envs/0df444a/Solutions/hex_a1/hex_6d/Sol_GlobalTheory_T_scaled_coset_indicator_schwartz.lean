-- Prove2me | solution 1 for GlobalTheory.T.scaled_coset_indicator_schwartz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:55:29.13376+00:00
-- url     : https://prove2.me/submissions/1757f733-8ffa-46cd-aa56-fd11365ec993

import Mathlib
import Definitions.hex_69.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledCosetIndicatorSchwartz
import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_a4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenScaledInt
import Definitions.hex_c9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledCosetIndicatorSchwartzStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_47.hex_02.Thm_GlobalTheory_EvAdm_indicator_coset_scaledInt_mem_SB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] (a : F), a ≠ 0 →
    ∀ r : κ → FiniteAdeleRing (𝓞 F) F,
      {y | y - r ∈ GlobalTheory.EvAdm.scaledInt F κ a}.indicator (fun _ => (1 : ℂ)) ∈ SB (κ → FiniteAdeleRing (𝓞 F) F) := by
  first | exact @GlobalTheory.EvAdm.indicator_coset_scaledInt_mem_SB | exact GlobalTheory.EvAdm.indicator_coset_scaledInt_mem_SB | (intros; apply GlobalTheory.EvAdm.indicator_coset_scaledInt_mem_SB <;> assumption)
end _root_.GlobalTheory.T

-- Prove2me | solution 1 for GlobalTheory.T.schwartz_adelic_slice_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:27:06.189827+00:00
-- url     : https://prove2.me/submissions/520b8899-5dbf-4464-a516-3010e9c379c9

import Mathlib
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzAdelicSliceSmooth
import Mathlib
import Definitions.hex_4e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvFinMkPt
import Definitions.hex_ea.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzAdelicSliceSmoothStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_b5.hex_0b.Thm_GlobalTheory_VacLine_slice_schA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.FinComm GlobalTheory.VacLine
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] (Ψ : (κ → AF F) → ℂ), Ψ ∈ schA F κ →
    (∀ y : κ → Af F, ∃ f : SInf F κ, ∀ x, slice Ψ x y = f x) ∧ ∀ x, slice Ψ x ∈ SB (κ → Af F) := by
  first | exact @GlobalTheory.VacLine.slice_schA | exact GlobalTheory.VacLine.slice_schA | (intros; apply GlobalTheory.VacLine.slice_schA <;> assumption)
end _root_.GlobalTheory.T

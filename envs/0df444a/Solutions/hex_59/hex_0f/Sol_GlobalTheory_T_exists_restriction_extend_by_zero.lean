-- Prove2me | solution 1 for GlobalTheory.T.exists_restriction_extend_by_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:30:07.591597+00:00
-- url     : https://prove2.me/submissions/b04e2136-14ee-4a6a-9cb5-97a004e35e81

import Mathlib
import Definitions.hex_d0.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRestrictionExtendByZero
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_7f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRestrictionExtendByZeroStatement
import Theorems.hex_ad.hex_0b.Thm_GlobalTheory_RestrS_exists_restr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] {κ₁ κ : Type} [Fintype κ₁] [Fintype κ] (j : κ₁ → κ), Function.Injective j →
    ∃ R : SInf F κ →L[ℂ] SInf F κ₁, ∀ f y, R f y = f (Function.extend j y 0) := by
  first | exact @GlobalTheory.RestrS.exists_restr | exact GlobalTheory.RestrS.exists_restr | (intros; apply GlobalTheory.RestrS.exists_restr <;> assumption)
end _root_.GlobalTheory.T

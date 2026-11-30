-- Prove2me | solution 1 for GlobalTheory.GLm.FirstPattern.eDat_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:15:47.807789+00:00
-- url     : https://prove2.me/submissions/9b17a76b-c600-4939-8804-518ebc8c5d72

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_c2.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsConjRenumber
import Definitions.hex_74.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TrFirstPattern

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.FirstPattern
namespace GlobalTheory.GLm.FirstPattern
theorem _root_.solution (g N : ℕ) [NeZero g] (P P' : Mt g N → Prop) (φ φ' : Mt g N → ZMod g)
    (ψ : AddChar (ZMod g) ℂ) (hP : ∀ M, P M ↔ P' M) (hφ : ∀ M, P' M → φ M = φ' M) :
    eDat g N P φ ψ = eDat g N P' φ' ψ := by
  obtain rfl : P = P' := funext fun M => propext (hP M)
  unfold eDat
  congr 1
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [hφ _ (Finset.mem_filter.1 hu).2]
end GlobalTheory.GLm.FirstPattern

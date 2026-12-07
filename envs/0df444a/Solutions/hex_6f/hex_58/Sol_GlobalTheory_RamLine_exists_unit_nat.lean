-- Prove2me | solution 1 for GlobalTheory.RamLine.exists_unit_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T21:00:13.434574+00:00
-- url     : https://prove2.me/submissions/d55b9195-8f06-4bc4-aa96-bb399bc4ee8e

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_4b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PowClassNumberIntegral
import Definitions.hex_a3.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenCongruenceIdelesAndRealFiniteParts
import Definitions.hex_9b.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTameRamified

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair ValuativeRel NumberField Filter
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RamLine
variable {D : D7}
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.RamLine
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] : ∃ N : ℕ, 2 < N ∧ valuation k (N : k) = 1 := by
  by_contra h
  push_neg at h
  have hle : ∀ n : ℕ, valuation k (n : k) ≤ 1 := fun n => natCast_mem (valuation k).integer n
  have h3 := lt_of_le_of_ne (hle 3) (h 3 (by norm_num))
  have h4 := lt_of_le_of_ne (hle 4) (h 4 (by norm_num))
  have := Valuation.map_sub_lt (valuation k) h4 h3
  norm_num at this
end GlobalTheory.RamLine

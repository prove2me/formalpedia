-- Prove2me | solution 1 for Formalism.L2.SG.Pf.UnipB.intDiv_smul_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:14:00.67774+00:00
-- url     : https://prove2.me/submissions/e743ff0d-e765-4ab0-b193-11a94a0b7b61

import Mathlib
import Definitions.hex_8d.hex_6d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipReal
import Definitions.hex_09.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipRat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.UnipB
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip
variable {E : Type*} [Field E] [NumberField E] [StarRing E]
variable {α β γ : Type*} [Fintype β]
namespace Formalism.L2.SG.Pf.UnipB
theorem _root_.solution {c : ℕ} (d : ℕ) {M : Matrix α β E} (hM : IntDiv c M) : IntDiv (d * c) ((d : E) • M) := by
  obtain ⟨A, hA, rfl⟩ := hM
  exact ⟨A, hA, by rw [smul_smul, Nat.cast_mul]⟩
end Formalism.L2.SG.Pf.UnipB

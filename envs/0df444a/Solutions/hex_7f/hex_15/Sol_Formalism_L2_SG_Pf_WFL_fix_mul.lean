-- Prove2me | solution 1 for Formalism.L2.SG.Pf.WFL.fix_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:25:01.071744+00:00
-- url     : https://prove2.me/submissions/2dd5e1d2-a3ac-4fa7-8fb7-f59760ff818e

import Mathlib
import Definitions.hex_42.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselLevi
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
import Definitions.hex_3c.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_QuotRaw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
open Formalism.L2.SG.SplitPrimeNormLemmas
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WFL
variable {k r : ℕ}
namespace Formalism.L2.SG.Pf.WFL
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} {e f : Fin r → Fin n → ℂ} {z : Fin n → ℂ} {a b : Formalism.REAL.UJ ε}
    (ha : (∀ c, uMat a *ᵥ e c = e c) ∧ (∀ c, uMat a *ᵥ f c = f c) ∧ uMat a *ᵥ z = z)
    (hb : (∀ c, uMat b *ᵥ e c = e c) ∧ (∀ c, uMat b *ᵥ f c = f c) ∧ uMat b *ᵥ z = z) :
    (∀ c, uMat (a * b) *ᵥ e c = e c) ∧ (∀ c, uMat (a * b) *ᵥ f c = f c) ∧ uMat (a * b) *ᵥ z = z := by
  refine ⟨fun c => ?_, fun c => ?_, ?_⟩
  · rw [show uMat (a * b) = uMat a * uMat b from rfl, ← Matrix.mulVec_mulVec, hb.1 c, ha.1 c]
  · rw [show uMat (a * b) = uMat a * uMat b from rfl, ← Matrix.mulVec_mulVec, hb.2.1 c, ha.2.1 c]
  · rw [show uMat (a * b) = uMat a * uMat b from rfl, ← Matrix.mulVec_mulVec, hb.2.2, ha.2.2]
end Formalism.L2.SG.Pf.WFL

-- Prove2me | solution 1 for GlobalTheory.LvT.LocF.incf_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T08:37:05.035299+00:00
-- url     : https://prove2.me/submissions/5530416e-ae07-490d-90d7-276799dfcf98

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_6b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimeIncidenceFiniteFibresStable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT
open Formalism.BasicNotions Classical NumberField
open GlobalTheory.LvT.LocF
variable {q : ℕ} {F : Type} [Field F] {Lc : LocF q F} {n : ℕ}
namespace GlobalTheory.LvT.LocF
theorem _root_.solution (h : GL (Fin n) Lc.K) (x : Fin n → Lc.K) :
    ∃ u, Matrix.mulVec (h : Matrix (Fin n) (Fin n) Lc.K) u = x :=
  ⟨Matrix.mulVec ((h⁻¹ : GL (Fin n) Lc.K) : Matrix (Fin n) (Fin n) Lc.K) x, by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]⟩
end GlobalTheory.LvT.LocF

-- Prove2me | solution 1 for GlobalTheory.SUTrunc.trunc_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:57:02.486564+00:00
-- url     : https://prove2.me/submissions/19361fab-1fe4-46d6-88c7-b7251ed21ba5

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_d6.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureDivMem
import Definitions.hex_e9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemClosureSpecialUnitarySupportedAtPlaces
import Theorems.hex_b9.hex_18.Thm_GlobalTheory_SUTrunc_idempotentTruncation_preserves_form
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published
open scoped TensorProduct
open Filter Topology
open GlobalTheory GlobalTheory.SUTrunc
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] {e : R}
namespace GlobalTheory.SUTrunc
theorem _root_.solution (he : e * e = e) {A B : Matrix n n R} (h : A * B = 1) :
    (1 + e • (A - 1)) * (1 + e • (B - 1)) = 1 := by
  have := idempotentTruncation_preserves_form he (A := A) (B := B) (J := 1) (by rw [Matrix.mul_one, h])
  rwa [Matrix.mul_one] at this
end GlobalTheory.SUTrunc

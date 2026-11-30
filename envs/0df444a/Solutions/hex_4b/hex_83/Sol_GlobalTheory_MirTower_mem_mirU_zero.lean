-- Prove2me | solution 1 for GlobalTheory.MirTower.mem_mirU_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:14:21.957442+00:00
-- url     : https://prove2.me/submissions/925fecba-c5b8-4806-9b44-54bed32e33bc

import Mathlib
import Definitions.hex_14.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerLawUpperTriangularUnipotentAdelic
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqColGenMulBlkU
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
open GlobalTheory GlobalTheory.MirTower
variable {R : Type} [CommRing R] {a : ℕ}
namespace GlobalTheory.MirTower
theorem _root_.solution {g : GL (Fin a) R} :
    g ∈ mirU R a 0 ↔ (∀ i k : Fin a, k < i → g.val i k = 0) ∧ ∀ i, g.val i i = 1 := by
  refine ⟨fun h => ⟨fun i k hk => ?_, fun i => ?_⟩, fun h i k _ hk => ?_⟩
  · rw [h i k (Nat.zero_le _) hk.le, Matrix.one_apply_ne hk.ne']
  · rw [h i i (Nat.zero_le _) le_rfl, Matrix.one_apply_eq]
  · rcases hk.eq_or_lt with rfl | h1
    · rw [h.2, Matrix.one_apply_eq]
    · rw [h.1 i k h1, Matrix.one_apply_ne h1.ne']
end GlobalTheory.MirTower

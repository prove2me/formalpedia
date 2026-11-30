-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BasicCover.pow_smul_eq_zero_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:09:08.94477+00:00
-- url     : https://prove2.me/submissions/7b3d556b-4bfc-43e0-acc7-5405072ee0d7

import Mathlib
import Definitions.hex_92.hex_69.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizationSheafGlueModules

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BasicCover
namespace GlobalTheory.CompanionTheory.BasicCover
theorem _root_.solution {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (t : R) (y : M) {n m : ℕ} (hnm : n ≤ m) (h : t ^ n • y = 0) : t ^ m • y = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [pow_add, mul_comm, mul_smul, h, smul_zero]
end GlobalTheory.CompanionTheory.BasicCover

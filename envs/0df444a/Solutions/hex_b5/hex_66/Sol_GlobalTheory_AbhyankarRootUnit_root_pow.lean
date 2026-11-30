-- Prove2me | solution 1 for GlobalTheory.AbhyankarRootUnit.root_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:19:04.891374+00:00
-- url     : https://prove2.me/submissions/bb297ab5-61ba-43cc-87b3-c10cad1dbf92

import Mathlib
import Definitions.hex_29.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocHomAlgebraMap
import Definitions.hex_55.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbhyankarRootMemMaximalIdealNonZeroDivisors
import Theorems.hex_f7.hex_9a.Thm_GlobalTheory_AbhyankarLocal_toNorm_coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbhyankarLocal.toNorm_coe



set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.AbhyankarRootUnit
open scoped TensorProduct
namespace GlobalTheory.AbhyankarRootUnit
theorem _root_.solution (S : Type) [CommRing S] (π : S) (e : ℕ) :
    AdjoinRoot.root (Polynomial.X ^ e - Polynomial.C π : Polynomial S) ^ e =
      algebraMap S (AdjoinRoot (Polynomial.X ^ e - Polynomial.C π : Polynomial S)) π := by
  have h := AdjoinRoot.eval₂_root (Polynomial.X ^ e - Polynomial.C π : Polynomial S)
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h
  rw [sub_eq_zero] at h
  rw [h]; rfl
end GlobalTheory.AbhyankarRootUnit

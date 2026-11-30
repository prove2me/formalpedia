-- Prove2me | solution 1 for GlobalTheory.AbhyankarRootUnit.root_not_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:19:03.648248+00:00
-- url     : https://prove2.me/submissions/f4042dcc-2153-414b-8e5a-d0795b1891b7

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
theorem _root_.solution (S : Type) [CommRing S] [IsLocalRing S] (π : S)
    (hπ : π ∈ maximalIdeal S) (e : ℕ) (he : 0 < e) :
    ¬ IsUnit (AdjoinRoot.root (Polynomial.X ^ e - Polynomial.C π : Polynomial S)) := by
  intro hu
  have hev : (Polynomial.X ^ e - Polynomial.C π : Polynomial S).eval₂
      (algebraMap S (ResidueField S)) 0 = 0 := by
    simp [Polynomial.eval₂_sub, zero_pow he.ne']
    exact hπ
  have := hu.map (AdjoinRoot.lift (algebraMap S (ResidueField S)) 0 hev)
  rw [AdjoinRoot.lift_root] at this
  exact not_isUnit_zero this
end GlobalTheory.AbhyankarRootUnit

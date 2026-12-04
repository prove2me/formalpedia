-- Prove2me | solution 1 for GlobalTheory.T.cartierDual_convPow_primePow_apply_pow
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T02:01:26.807834+00:00
-- url     : https://prove2.me/submissions/d6f4d7e5-ac28-4449-9cb0-71584ec74575

import Mathlib
import Definitions.hex_aa.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierDualConvPowPrimePowApplyPow
import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_b4.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierDualConvPowPrimePowApplyPowStatement
import Theorems.hex_34.hex_e4.Thm_GlobalTheory_PDivGroup_convPow_primePow_apply_pow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000
theorem solution : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (h : (p : R) = 0) (G : PDivGroup p R) (n r : ℕ) (χ : CartierDual R (G.A n)) (a : G.A n), (χ ^ p ^ r) (a ^ p ^ r) = χ (mulBy R (G.A n) (p ^ r) a) ^ p ^ r := by
  first | exact @GlobalTheory.PDivGroup.convPow_primePow_apply_pow | (intros; apply GlobalTheory.PDivGroup.convPow_primePow_apply_pow <;> all_goals assumption)

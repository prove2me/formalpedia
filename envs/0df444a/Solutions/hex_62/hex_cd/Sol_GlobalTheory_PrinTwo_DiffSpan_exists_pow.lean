-- Prove2me | solution 1 for GlobalTheory.PrinTwo.DiffSpan.exists_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:30:42.163425+00:00
-- url     : https://prove2.me/submissions/f92dcc3b-d234-45d9-84f2-4e2aaea733e5

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_43.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BallIndicatorSmallerBallsSumStatement
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferenceSpanLeStableSubspace
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_PrinTwo_bchar_one
import Theorems.hex_20.hex_34.Thm_GlobalTheory_PrinTwo_coordL_apply
import Theorems.hex_a8.hex_07.Thm_GlobalTheory_PrinTwo_evL_apply
import Theorems.hex_0a.hex_ac.Thm_GlobalTheory_PrinTwo_val_bor
import Theorems.hex_80.hex_73.Thm_GlobalTheory_PrinTwo_val_nL
import Theorems.hex_60.hex_9b.Thm_GlobalTheory_PrinTwo_val_nU
import Theorems.hex_56.hex_f5.Thm_GlobalTheory_PrinTwo_val_tD
import Theorems.hex_45.hex_7c.Thm_GlobalTheory_PrinTwo_val_wE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.PrinTwo.bchar_one
attribute [local simp] GlobalTheory.PrinTwo.coordL_apply
attribute [local simp] GlobalTheory.PrinTwo.evL_apply
attribute [local simp] GlobalTheory.PrinTwo.val_bor
attribute [local simp] GlobalTheory.PrinTwo.val_nL
attribute [local simp] GlobalTheory.PrinTwo.val_nU
attribute [local simp] GlobalTheory.PrinTwo.val_tD
attribute [local simp] GlobalTheory.PrinTwo.val_wE



set_option autoImplicit false
noncomputable section
open ValuativeRel
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.DiffSpan
open GlobalTheory.PrinTwo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.PrinTwo.DiffSpan
theorem _root_.solution (t : kˣ) (ht : 1 < valuation k (t : k)) (z : k) (s : kˣ) :
    ∃ n : ℕ, valuation k z ≤ valuation k (((t ^ n * s : kˣ)) : k) := by
  obtain ⟨n, hn⟩ := MulArchimedean.arch (valuation k z / valuation k (s : k)) ht
  refine ⟨n, ?_⟩
  have hs : valuation k (s : k) ≠ 0 := by simp
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow]
  calc valuation k z = valuation k z / valuation k (s : k) * valuation k (s : k) := by
        rw [div_mul_cancel₀ _ hs]
    _ ≤ valuation k (t : k) ^ n * valuation k (s : k) := by gcongr
end GlobalTheory.PrinTwo.DiffSpan

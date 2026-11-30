-- Prove2me | solution 1 for GlobalTheory.ConstHT.hodgeTate_smul_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:11:26.328515+00:00
-- url     : https://prove2.me/submissions/bcfce293-0fd2-4c95-b6f7-db640db4fa19

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_a3.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantPDivGroupOmegaTrivialHodgeTateBasis
import Theorems.hex_f2.hex_e3.Thm_GlobalTheory_PDiv_pow_dvd_sub_digit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup Coalgebra Bialgebra WithConv
open GlobalTheory GlobalTheory.ConstHT
namespace GlobalTheory.ConstHT
theorem _root_.solution {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] (G : PDivGroup p O)
    (a : ℤ_[p]) (t : G.Tate) (n : ℕ) :
    (hodgeTate G (a • t)).1 n = (digit n a : O) • (hodgeTate G t).1 n := by
  obtain ⟨c, hc⟩ := pow_dvd_sub_digit n a
  have ha : a = (digit n a : ℤ_[p]) + (p : ℤ_[p]) ^ n * c := by rw [← hc]; ring
  have h2 : (hodgeTate G ((p : ℤ_[p]) ^ n • (c • t))).1 n = 0 := by
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, map_nsmul]
    change (p ^ n) • ((hodgeTate G (c • t)).1 n) = 0
    rw [← Nat.cast_smul_eq_nsmul O, Nat.cast_pow]
    exact G.dual.pow_smul_cot n _
  have h3 : (hodgeTate G ((digit n a : ℤ_[p]) • t)).1 n = (digit n a : O) • (hodgeTate G t).1 n := by
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul O]
    rfl
  have e1 : a • t = (digit n a : ℤ_[p]) • t + (p : ℤ_[p]) ^ n • (c • t) := by
    rw [← mul_smul, ← add_smul, ← ha]
  rw [e1, map_add]
  change (hodgeTate G _).1 n + (hodgeTate G _).1 n = _
  rw [h2, add_zero, h3]
end GlobalTheory.ConstHT

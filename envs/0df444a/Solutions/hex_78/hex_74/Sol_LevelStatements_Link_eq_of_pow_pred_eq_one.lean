-- Prove2me | solution 1 for LevelStatements.Link.eq_of_pow_pred_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T22:39:44.508826+00:00
-- url     : https://prove2.me/submissions/3707351f-70d4-48c3-9d18-71aca0014a5f

import Mathlib
import Definitions.hex_e2.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_ConstantCoeffAeval
import Definitions.hex_22.hex_10.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_EmultiplicityEqValuation
import Definitions.hex_ed.hex_f5.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_PowValMemPrimitiveRoots

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelStatements LevelStatements.Link
open PowerSeries
namespace LevelStatements.Link
theorem _root_.solution {l : ℕ} [Fact l.Prime] (s : ℕ) (a b : ZMod (l ^ (s + 1)))
    (ha : a ^ (l - 1) = 1) (hb : b ^ (l - 1) = 1) (hab : (l : ZMod (l ^ (s + 1))) ∣ b - a) :
    b = a := by
  have hp : l.Prime := Fact.out
  have h2 := hp.two_le
  set x := b - a with hx
  have hba : b = a + x := by rw [hx]; ring
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion
    (Polynomial.X ^ (l - 1) : Polynomial (ZMod (l ^ (s + 1)))) a x
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.derivative_X_pow,
    Polynomial.eval_mul, Polynomial.eval_C] at hk
  rw [← hba, ha, hb] at hk
  have hlpow : (l : ZMod (l ^ (s + 1))) ^ (s + 1) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hxpow : x ^ (s + 1) = 0 := by
    obtain ⟨t, ht⟩ := hab
    rw [ht, mul_pow, hlpow, zero_mul]
  have hkx : IsNilpotent (k * x) := ⟨s + 1, by rw [mul_pow, hxpow, mul_zero]⟩
  have hl1 : IsUnit ((l - 1 : ℕ) : ZMod (l ^ (s + 1))) := by
    rw [ZMod.isUnit_iff_coprime]
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hinv : a * a ^ (l - 1 - 1) = 1 := by
    rw [← pow_succ', show l - 1 - 1 + 1 = l - 1 by omega, ha]
  have ha' : IsUnit a := ⟨⟨a, a ^ (l - 1 - 1), hinv, by rw [mul_comm]; exact hinv⟩, rfl⟩
  have hU : IsUnit (((l - 1 : ℕ) : ZMod (l ^ (s + 1))) * a ^ (l - 1 - 1) + k * x) :=
    hkx.isUnit_add_left_of_commute (hl1.mul (ha'.pow _)) (Commute.all _ _)
  have hx0 : x * (((l - 1 : ℕ) : ZMod (l ^ (s + 1))) * a ^ (l - 1 - 1) + k * x) = 0 := by
    linear_combination (-1 : ZMod (l ^ (s + 1))) * hk
  have hx' : x = 0 := hU.mul_left_eq_zero.mp hx0
  exact sub_eq_zero.mp hx'
end LevelStatements.Link

-- Prove2me | solution 1 for LevelStatements.Link.exists_toZModPow_eq_of_pow_pred_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T23:00:04.859287+00:00
-- url     : https://prove2.me/submissions/fa7f8f54-1830-42c0-8e78-d9422e8fe2c1

import Mathlib
import Definitions.hex_e2.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_ConstantCoeffAeval
import Definitions.hex_22.hex_10.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_EmultiplicityEqValuation
import Definitions.hex_ed.hex_f5.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_PowValMemPrimitiveRoots
import Theorems.hex_78.hex_74.Thm_LevelStatements_Link_eq_of_pow_pred_eq_one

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
theorem _root_.solution {l : ℕ} [Fact l.Prime] {Δ : Type*} (om : Δ → ℤ_[l])
    (hom : ∀ j, om j ^ (l - 1) = 1)
    (hom' : ∀ a : ZMod l, a ≠ 0 → ∃ j, PadicInt.toZMod (om j) = a) (s : ℕ)
    (a : ZMod (l ^ (s + 1))) (ha : a ^ (l - 1) = 1) :
    ∃ j, PadicInt.toZModPow (s + 1) (om j) = a := by
  have hp : l.Prime := Fact.out
  have h2 := hp.two_le
  haveI : NeZero (l ^ (s + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hdvd : l ∣ l ^ (s + 1) := dvd_pow_self l (Nat.succ_ne_zero s)
  set π := ZMod.castHom hdvd (ZMod l) with hπ
  have hψ : π.comp (PadicInt.toZModPow (s + 1)) = (PadicInt.toZMod : ℤ_[l] →+* ZMod l) := by
    apply ZMod.ringHom_eq_of_ker_eq
    have m1 := RingHom.ker_isMaximal_of_surjective _
      (ZMod.ringHom_surjective (π.comp (PadicInt.toZModPow (s + 1))))
    have m2 := RingHom.ker_isMaximal_of_surjective _
      (ZMod.ringHom_surjective (PadicInt.toZMod : ℤ_[l] →+* ZMod l))
    rw [IsLocalRing.eq_maximalIdeal m1, IsLocalRing.eq_maximalIdeal m2]
  have key : ∀ y : ZMod (l ^ (s + 1)), π y = 0 → (l : ZMod (l ^ (s + 1))) ∣ y := by
    intro y hy
    rw [← ZMod.natCast_zmod_val y, map_natCast] at hy
    obtain ⟨t, ht⟩ := (CharP.cast_eq_zero_iff (ZMod l) l y.val).mp hy
    refine ⟨(t : ZMod (l ^ (s + 1))), ?_⟩
    rw [← ZMod.natCast_zmod_val y, ht, Nat.cast_mul]
  have ha0 : π a ≠ 0 := by
    intro h0
    have hpa : π a ^ (l - 1) = 1 := by rw [← map_pow, ha, map_one]
    rw [h0, zero_pow (by omega)] at hpa
    exact zero_ne_one hpa
  obtain ⟨j, hj⟩ := hom' (π a) ha0
  refine ⟨j, eq_of_pow_pred_eq_one s a _ ha ?_ ?_⟩
  · rw [← map_pow, hom j, map_one]
  · have hc : π (PadicInt.toZModPow (s + 1) (om j)) = PadicInt.toZMod (om j) :=
      RingHom.congr_fun hψ (om j)
    have hk : π (PadicInt.toZModPow (s + 1) (om j) - a) = 0 := by
      rw [map_sub, hc, hj, sub_self]
    exact key _ hk
end LevelStatements.Link

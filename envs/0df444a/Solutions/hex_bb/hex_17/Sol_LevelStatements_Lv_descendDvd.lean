-- Prove2me | solution 1 for LevelStatements.Lv.descendDvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:23:59.492204+00:00
-- url     : https://prove2.me/submissions/f403fc96-05ef-43b1-bbae-4e47edad2019

import Definitions.hex_ba.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_ConstSectionStatement
import Definitions.hex_4d.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_EqZeroOfBlockSumEqZero
import Theorems.hex_d4.hex_d8.Thm_LevelStatements_Lv_blockSum_sub
import Theorems.hex_7f.hex_c3.Thm_LevelStatements_Lv_blockSplit_zero
import Theorems.hex_13.hex_ae.Thm_LevelStatements_Lv_eq_zero_of_blockSum_eq_zero
import Theorems.hex_9e.hex_56.Thm_LevelStatements_Lv_blockSum_blockInverse
import Theorems.hex_61.hex_81.Thm_LevelStatements_Lv_blockSplit_coeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace LevelStatements.Lv
open PowerSeries
section Ln03DescendDvd
variable {O : Type} [CommRing O]
end Ln03DescendDvd
private theorem power_series_block_sum_injective {O : Type} [CommRing O] {ι : PowerSeries O →ₐ[O] PowerSeries O} {m : ℕ} {w : PowerSeries O}
    (hX : ι X = w * X ^ m) (hm : 0 < m) (hw0 : IsUnit (constantCoeff w))
    {b b' : Fin m → PowerSeries O} (h : powerSeriesBlockSum ι m b = powerSeriesBlockSum ι m b') : b = b' := by
  have e := blockSplit_coeff hm (b - b')
  have hd : powerSeriesBlockSum ι m (powerSeriesBlockSplit m fun n => coeff (n / m) ((b - b') ⟨n % m, Nat.mod_lt _ hm⟩)) = 0 := by
    rw [e, blockSum_sub, h, sub_self]
  have hz : (fun n => coeff (n / m) ((b - b') ⟨n % m, Nat.mod_lt _ hm⟩)) = (0 : ℕ → O) :=
    funext fun n => eq_zero_of_blockSum_eq_zero hX hm hw0 _ hd n
  rw [hz, blockSplit_zero] at e
  exact sub_eq_zero.mp e.symm
end LevelStatements.Lv
end
end

set_option autoImplicit false
noncomputable section
open LevelStatements LevelStatements.Lv
open PowerSeries
namespace LevelStatements.Lv
theorem _root_.solution : DescendDvdStatement := by
  unfold DescendDvdStatement
  intro O _ ι m hm hex
  obtain ⟨w, hw⟩ := hex
  have hw0 : IsUnit (constantCoeff (w : PowerSeries O)) := (Units.isUnit w).map constantCoeff
  have e0 : ∀ a : PowerSeries O, powerSeriesBlockSum ι m (fun i => if (i : ℕ) = 0 then a else 0) = ι a := by
    intro a
    unfold powerSeriesBlockSum
    rw [Finset.sum_eq_single ⟨0, hm⟩]
    · simp
    · intro i _ hi
      have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ _) h
  refine ⟨?_, ?_⟩
  · intro p q hpq
    have hb := power_series_block_sum_injective hw hm hw0 (b := fun i => if (i : ℕ) = 0 then p else 0)
      (b' := fun i => if (i : ℕ) = 0 then q else 0) (by rw [e0, e0, hpq])
    have := congrFun hb ⟨0, hm⟩
    simpa using this
  · rintro p a ⟨c, hc⟩
    obtain ⟨d, hd⟩ : ∃ d : Fin m → PowerSeries O, powerSeriesBlockSum ι m d = c :=
      ⟨_, blockSum_blockInverse hw hm hw0 c⟩
    have key : powerSeriesBlockSum ι m (fun i => p * d i) =
        powerSeriesBlockSum ι m (fun i => if (i : ℕ) = 0 then a else 0) := by
      rw [e0, hc, ← hd]
      unfold powerSeriesBlockSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul]
      ring
    have h0 : p * d ⟨0, hm⟩ = a := by
      simpa using congrFun (power_series_block_sum_injective hw hm hw0 key) ⟨0, hm⟩
    exact ⟨d ⟨0, hm⟩, h0.symm⟩
end LevelStatements.Lv

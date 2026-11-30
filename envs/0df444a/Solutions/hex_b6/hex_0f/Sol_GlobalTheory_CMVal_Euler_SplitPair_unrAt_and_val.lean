-- Prove2me | solution 1 for GlobalTheory.CMVal.Euler.SplitPair.unrAt_and_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T12:38:21.967591+00:00
-- url     : https://prove2.me/submissions/3a171185-969d-43c3-92d7-42e35ad5b365

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_fc.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValIotaLeOfMem
import Definitions.hex_5e.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitsInCMFieldTwoPrimesDegreeOne
import Definitions.hex_3c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharUnramifiedInverseSplitPair
import Theorems.hex_ee.hex_f5.Thm_GlobalTheory_CMVal_Euler_SplitPair_eq_exp_of_le
import Theorems.hex_65.hex_27.Thm_GlobalTheory_CMVal_Euler_SplitPair_exists_int_cong
import Theorems.hex_e9.hex_11.Thm_GlobalTheory_CMVal_Euler_SplitPair_coe_locF
import Theorems.hex_d6.hex_a4.Thm_GlobalTheory_CMVal_Euler_SplitPair_loc_mul_loc
import Theorems.hex_fe.hex_6d.Thm_Formalism_L2_Host_HChar_val_eq
import Theorems.hex_c5.hex_31.Thm_GlobalTheory_CMVal_Euler_SplitPlace_split_place
import Theorems.hex_35.hex_2c.Thm_GlobalTheory_CMVal_Euler_sub_coord
import Theorems.hex_13.hex_6b.Thm_GlobalTheory_CMVal_Euler_val_iota_le_iff
import Theorems.hex_20.hex_d7.Thm_GlobalTheory_CMVal_Euler_val_iota_le_of_mem
import Theorems.hex_6d.hex_cd.Thm_GlobalTheory_CMVal_OrderUnits_val_int_le
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.CMVal.Euler
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.Euler GlobalTheory.CMVal.Euler.SplitPair
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.CMVal.Euler.SplitPair
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (χ : HChar E) (v : HeightOneSpectrum (OF E))
    (P P' : HeightOneSpectrum (𝓞 E)), TrivOnF χ → Splits v → Over P v → Over P' v → P ≠ P' → LevelLe χ P' 1 → UnrAt χ P →
    UnrAt χ P' ∧ val χ P' = (val χ P)⁻¹ := by
  intro E _ _ _ χ v P P' hF hs hP hP' hne hlev hun
  obtain ⟨h2, hef⟩ := GlobalTheory.CMVal.Euler.SplitPlace.split_place E v hs
  have hmul := loc_mul_loc hF hP hP' hne (h2 P P' hP hP' hne)
  have hval : ∀ R, Over R v → ∀ (n : ℕ) (a : OF E), a ∈ v.asIdeal ^ n → a ∉ v.asIdeal ^ (n + 1) →
      Valued.v (iota a R) = WithZero.exp (-(n : ℤ)) := fun R hR n a h h' => by
    refine eq_exp_of_le (val_iota_le_of_mem hR n h) fun h3 => h' ?_
    rw [← (hef R hR).2.1, ← val_iota_le_iff]
    convert h3 using 2
    push_cast; ring
  have hun' : UnrAt χ P' := by
    intro u hu
    have hu1 : Valued.v (u : P'.adicCompletion E) = 1 := hu
    obtain ⟨b, hb⟩ := exists_int_cong P' u hu1.le
    obtain ⟨a, ha⟩ := (hef P' hP').2.2 b
    have h3 := OrderUnits.val_int_le P' 1 _ (by simpa using ha)
    have h4 : Valued.v (iota a P' - u) ≤ WithZero.exp (-((1 : ℕ) : ℤ)) := by
      rw [map_sub (algebraMap (𝓞 E) E), map_sub (algebraMap E (Af E)), sub_coord] at h3
      have := Valuation.map_sub_le _ hb h3
      rw [sub_sub_sub_cancel_left] at this
      exact this
    have hlt : WithZero.exp (-((1 : ℕ) : ℤ)) < 1 := by
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
    have h5 : Valued.v (iota a P') = 1 := by
      rw [Valuation.map_eq_of_sub_lt _ (hu1 ▸ h4.trans_lt hlt), hu1]
    have hav : a ∉ v.asIdeal ^ (0 + 1) := fun h => (h5 ▸ val_iota_le_of_mem hP' 1 h).not_gt hlt
    have ha0 : a ≠ 0 := fun h => hav (h ▸ zero_mem _)
    have h6 : χ.loc P (locF P a ha0) = 1 := hun _ (by
      show Valued.v (iota a P) = 1
      simpa using hval P hP 0 a (by simp) hav)
    have h7 := hmul a ha0
    rw [h6, one_mul] at h7
    have h8 : χ.loc P' (locF P' a ha0 / u) = 1 := by
      refine hlev _ ?_ ?_
      · show Valued.v ((locF P' a ha0 / u : (P'.adicCompletion E)ˣ) : P'.adicCompletion E) = 1
        rw [Units.val_div_eq_div_val, map_div₀, coe_locF, h5, hu1, div_one]
      · rw [Units.val_div_eq_div_val, div_sub_one u.ne_zero, map_div₀, hu1, div_one, coe_locF]
        exact h4
    rw [map_div, div_eq_one, h7] at h8
    exact h8.symm
  refine ⟨hun', ?_⟩
  obtain ⟨a, ha, ha'⟩ := Ideal.exists_mem_pow_notMem_pow_succ v.asIdeal v.ne_bot v.isPrime.ne_top 1
  have ha0 : a ≠ 0 := fun h => ha' (h ▸ zero_mem _)
  have h7 := hmul a ha0
  have hunif : ∀ R, Over R v → Formalism.L2.Host.IsUnifAt R (locF R a ha0) := fun R hR => by
    show Valued.v (iota a R) = WithZero.exp (-1 : ℤ)
    simpa using hval R hR 1 a ha ha'
  rw [χ.val_eq hun _ (hunif P hP), χ.val_eq hun' _ (hunif P' hP')] at h7
  exact eq_inv_of_mul_eq_one_right h7
end GlobalTheory.CMVal.Euler.SplitPair

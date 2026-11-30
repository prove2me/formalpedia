-- Prove2me | solution 1 for Formalism.MainNotions.J.auxiliary_prime_size_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:59:18.974548+00:00
-- url     : https://prove2.me/submissions/ef25a376-a33a-490e-b824-48d7c53a2165

import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
import Definitions.hex_10.hex_05.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_LogEightBound_ProgTwo
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_d3.hex_ec.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_FamilyAuxiliaryPrimeSize
import Theorems.hex_17.hex_97.Thm_Formalism_HermitianLattices_Ext_B4_progTwo
import Theorems.hex_98.hex_c5.Thm_Formalism_MainNotions_AbsolutelyIrreducibleSpan_absNorm_ccK_pos
import Theorems.hex_41.hex_4b.Thm_Formalism_MainNotions_AbsolutelyIrreducibleSpan_auxiliary_prime_admissible_of_prime
import Theorems.hex_57.hex_47.Thm_Formalism_MainNotions_AbsolutelyIrreducibleSpan_condE_pos
import Theorems.hex_0f.hex_02.Thm_Formalism_MainNotions_AbsolutelyIrreducibleSpan_rPr_mem
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions
namespace Formalism.MainNotions.J
theorem _root_.solution : ∃ C : ℝ, 0 < C ∧ ∀ (D : D7) (L : SizeData₂ D),
    Ideal.absNorm D.host.ccK ≤ AbsolutelyIrreducibleSpan.rPr D * LevelStarExponents.condE D →
    C * Real.log ((AbsolutelyIrreducibleSpan.rPr D * LevelStarExponents.condE D : ℕ) : ℝ) ^ 2 ≤ L.sc.L → AbsolutelyIrreducibleSpan.adm9 D L := by
  obtain ⟨C, hC, h⟩ := Formalism.HermitianLattices.Ext.B4.progTwo
  refine ⟨C, hC, fun D L hN hS => ?_⟩
  have hc4 : 4 ≤ LevelStarExponents.condE D := by
    have h1 := AbsolutelyIrreducibleSpan.condE_pos D
    have hd : 4 ∣ LevelStarExponents.condE D := by
      unfold LevelStarExponents.condE
      have h4 : 4 ∣ D.host.QS :=
        (show (4 : ℕ) ∣ 2 ^ (D.R.e + 2) from pow_dvd_pow 2 (by omega : 2 ≤ D.R.e + 2)).trans D.host.tower_dvd
      exact (h4.mul_right _).mul_right _
    exact Nat.le_of_dvd h1 hd
  have hr : 1 ≤ AbsolutelyIrreducibleSpan.rPr D := (AbsolutelyIrreducibleSpan.rPr_mem D).1.one_lt.le
  have hM : 3 ≤ AbsolutelyIrreducibleSpan.rPr D * LevelStarExponents.condE D := by nlinarith
  obtain ⟨p, -, -, hp, -, hp1, -, hlp, -⟩ := h _ hM
  have hgt : AbsolutelyIrreducibleSpan.rPr D * LevelStarExponents.condE D < p := by
    have h2 : p % (AbsolutelyIrreducibleSpan.rPr D * LevelStarExponents.condE D) = 1 % (AbsolutelyIrreducibleSpan.rPr D * LevelStarExponents.condE D) := hp1
    rw [Nat.mod_eq_of_lt (by omega : 1 < AbsolutelyIrreducibleSpan.rPr D * LevelStarExponents.condE D)] at h2
    by_contra hn
    have hle : p ≤ AbsolutelyIrreducibleSpan.rPr D * LevelStarExponents.condE D := not_lt.1 hn
    rcases Nat.lt_or_ge p (AbsolutelyIrreducibleSpan.rPr D * LevelStarExponents.condE D) with h3 | h3
    · rw [Nat.mod_eq_of_lt h3] at h2
      exact hp.one_lt.ne' h2
    · have : p = AbsolutelyIrreducibleSpan.rPr D * LevelStarExponents.condE D := le_antisymm hle h3
      rw [this, Nat.mod_self] at h2
      omega
  refine AbsolutelyIrreducibleSpan.auxiliary_prime_admissible_of_prime D L p hp ?_ ?_ (le_trans hlp hS)
  · have h2 : p % (AbsolutelyIrreducibleSpan.rPr D * LevelStarExponents.condE D) = 1 % (AbsolutelyIrreducibleSpan.rPr D * LevelStarExponents.condE D) := hp1
    rwa [Nat.mod_eq_of_lt (by omega : 1 < AbsolutelyIrreducibleSpan.rPr D * LevelStarExponents.condE D)] at h2
  · intro hd
    have := Nat.le_of_dvd (AbsolutelyIrreducibleSpan.absNorm_ccK_pos D) hd
    omega
end Formalism.MainNotions.J

-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.exists_bb_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T07:40:52.291867+00:00
-- url     : https://prove2.me/submissions/3408bc71-cf19-436b-893e-ba1fd62d2172

import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_93.hex_66.Def_Formalism_TameInertiaTowers_TowerFieldFoundations
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Theorems.hex_66.hex_61.Thm_Formalism_MainNotions_Inhab_exc_dvd_prod
import Theorems.hex_3a.hex_06.Thm_Formalism_MainNotions_Inhab_not_exc_of_cong

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField
open scoped Pointwise
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (m g0 : ℕ) (hm : m ≠ 0) (hg0 : g0.Prime) : ∃ g1 : ℕ, g0 < g1 ∧ g1.Prime ∧
    g1 ≡ 1 [MOD m] ∧ Disjoint (Formalism.CyclotomicNorms.BB 9 g0) (Formalism.CyclotomicNorms.BB 9 g1) := by
  set P : ℕ := g0 * ∏ i ∈ Finset.range 9, (g0 ^ (i + 1) - 1) with hP
  have hP0 : 0 < P := by
    refine Nat.mul_pos hg0.pos (Finset.prod_pos fun i _ => ?_)
    exact Nat.sub_pos_of_lt (Nat.one_lt_pow (Nat.succ_ne_zero i) hg0.one_lt)
  set M : ℕ := (m * P) ^ 4 with hM
  have hmP : 0 < m * P := Nat.mul_pos (Nat.pos_of_ne_zero hm) hP0
  have hM0 : 0 < M := pow_pos hmP 4
  have hPM : P ≤ M := by
    calc P ≤ m * P := Nat.le_mul_of_pos_left P (Nat.pos_of_ne_zero hm)
      _ ≤ (m * P) ^ 4 := Nat.le_self_pow (by norm_num) _
  have hco : (1 + M).Coprime (M ^ 2) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_add_self_left]
    exact Nat.coprime_one_left M
  obtain ⟨g1, hgt, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (M ^ 7 + M + 1 + g0) (q := M ^ 2) (a := 1 + M)
    (pow_ne_zero 2 hM0.ne') hco
  obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' (show 1 + M ≤ g1 by omega)).1 hmod.symm
  have hg1 : g1 = 1 + M + M ^ 2 * c := by omega
  have hbig : M ^ 7 ≤ g1 := by omega
  have hmM : m ∣ M := (Dvd.intro P rfl).trans (dvd_pow_self _ (by norm_num))
  refine ⟨g1, by omega, hp, ?_, ?_⟩
  · have h1 : g1 ≡ 1 + M [MOD m] := hmod.of_dvd (hmM.trans (dvd_pow_self M (by norm_num)))
    have h2 : 1 + M ≡ 1 + 0 [MOD m] := Nat.ModEq.add_left 1 ((Nat.modEq_zero_iff_dvd).2 hmM)
    exact h1.trans h2
  · rw [Set.disjoint_left]
    intro l hl0 hl1
    have hlP : l.Prime ∧ l ∣ P := by
      rcases hl0 with h | ⟨e, h1, h9, h⟩
      · rw [Set.mem_singleton_iff.1 h]; exact ⟨hg0, Dvd.intro _ rfl⟩
      · exact ⟨h.1, (exc_dvd_prod hg0.pos h1 h9 h).trans (Dvd.intro_left _ rfl)⟩
    rcases hl1 with h | ⟨e, h1, h9, h⟩
    · have := Nat.le_of_dvd hP0 hlP.2
      rw [Set.mem_singleton_iff.1 h] at this
      have : M ≤ M ^ 7 := Nat.le_self_pow (by norm_num) _
      omega
    · exact not_exc_of_cong hlP.1 (pow_dvd_pow_of_dvd (hlP.2.trans (Dvd.intro_left _ rfl)) 4) hM0 hg1 hbig h1 h9 h
end Formalism.MainNotions.Inhab

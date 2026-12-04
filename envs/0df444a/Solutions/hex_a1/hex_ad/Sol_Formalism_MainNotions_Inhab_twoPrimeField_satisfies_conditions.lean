-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.twoPrimeField_satisfies_conditions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:18:02.148473+00:00
-- url     : https://prove2.me/submissions/307bf29e-7ae7-4fb1-8a2c-56e3e27d26af

import Definitions.hex_8a.hex_95.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldMemLevelOfCoprime
import Definitions.hex_4a.hex_7e.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldSatisfiesConditions
import Theorems.hex_40.hex_77.Thm_Formalism_MainNotions_Inhab_Base_facts_of_mod
import Theorems.hex_2e.hex_27.Thm_Formalism_MainNotions_Inhab_Base_first_prime_modEq_one
import Theorems.hex_77.hex_52.Thm_Formalism_MainNotions_Inhab_Base_second_prime_modEq_one
import Theorems.hex_d3.hex_00.Thm_Formalism_MainNotions_Inhab_Base_mod_eq_one
import Theorems.hex_29.hex_c9.Thm_Formalism_MainNotions_Inhab_twoPrimeField_split_of_modEq
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_10.hex_3a.Thm_Formalism_MainNotions_Inhab_norm_form
import Theorems.hex_c3.hex_5c.Thm_P2M_Formalism_MainNotions_Inhab_norm_form__17a2bd752311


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
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField IsDedekindDomain
open scoped Pointwise
variable {R : Ranks} {x eps Cp CT : ℝ} (B : Base R x eps Cp CT)
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (u0 : R.A) (ex : Finset ℕ) : HostOk x eps Cp (host2 B u0 ex) where
  good := B.good
  split_tie := le_refl _
  g_win := by intro i; fin_cases i; exacts [B.first_prime_in_window, B.second_prime_in_window]
  g_norm := by
    intro i; fin_cases i
    · obtain ⟨u, v, h⟩ := B.first_prime_norm_form
      obtain ⟨π, h1, h2, -⟩ := norm_form (host2 B u0 ex) u v B.g0 _ h
      exact ⟨π, h1, h2⟩
    · obtain ⟨u, v, h⟩ := B.second_prime_norm_form
      obtain ⟨π, h1, h2, -⟩ := norm_form (host2 B u0 ex) u v B.g1 _ h
      exact ⟨π, h1, h2⟩
  g_norm1 := by
    intro i; fin_cases i
    · obtain ⟨u, v, h⟩ := B.first_prime_norm_form
      exact norm_form' (host2 B u0 ex) u v B.g0 _ h
    · obtain ⟨u, v, h⟩ := B.second_prime_norm_form
      exact norm_form' (host2 B u0 ex) u v B.g1 _ h
  g_mod := by intro i; fin_cases i; exacts [B.mod_eq_one B.first_prime_modEq_one, B.mod_eq_one B.second_prime_modEq_one]
  thyp := by
    refine ⟨fun k => ?_, B.bb, fun k => ?_⟩
    · fin_cases k; exacts [B.mod_eq_one B.first_prime_modEq_one, B.mod_eq_one B.second_prime_modEq_one]
    · fin_cases k
      · obtain ⟨-, -, h1, -, -, -, h5⟩ := B.facts_of_mod B.first_prime_isPrime B.first_prime_modEq_one; exact ⟨h1, h5⟩
      · obtain ⟨-, -, h1, -, -, -, h5⟩ := B.facts_of_mod B.second_prime_isPrime B.second_prime_modEq_one; exact ⟨h1, h5⟩
  g_split := by
    intro k; fin_cases k
    · exact (twoPrimeField_split_of_modEq B u0 ex B.first_prime_isPrime B.first_prime_modEq_one).2.1
    · exact (twoPrimeField_split_of_modEq B u0 ex B.second_prime_isPrime B.second_prime_modEq_one).2.1
  g_cls := by
    intro k; fin_cases k
    · exact (twoPrimeField_split_of_modEq B u0 ex B.first_prime_isPrime B.first_prime_modEq_one).1
    · exact (twoPrimeField_split_of_modEq B u0 ex B.second_prime_isPrime B.second_prime_modEq_one).1
  pde_split := ⟨(twoPrimeField_split_of_modEq B u0 ex B.pde_prime (B.pde_mod.of_mul_left _)).2.2,
    (twoPrimeField_split_of_modEq B u0 ex B.pde'_prime (B.pde'_mod.of_mul_left _)).2.2⟩
  pde_cls := ⟨(twoPrimeField_split_of_modEq B u0 ex B.pde_prime (B.pde_mod.of_mul_left _)).1,
    (twoPrimeField_split_of_modEq B u0 ex B.pde'_prime (B.pde'_mod.of_mul_left _)).1⟩
  pde_log := B.pde_log
  ccK_norm := Ideal.absNorm_top
  secondSet_card_lower_bound := B.T2_card
  o_tie := B.o_tie
  QS_tie := B.QS_tie
  secondTorsion_card_pos := by
    have h := B.T2_card
    have hn0 : 0 < R.n0 := addOrderOf_pos _
    have hL : (0 : ℝ) < B.Lw := by exact_mod_cast (lt_of_lt_of_le two_pos B.two_le_Lw)
    have : (0 : ℝ) < B.T2.card := lt_of_lt_of_le (by positivity) h
    exact_mod_cast this
  secondTorsion_card_le := by
    have hsub : B.T2 ⊆ Finset.range R.n0 := by
      intro s hs
      have h1 := B.second_set_range s hs
      have h2 := B.two_le_Lw
      have h3 : s ≤ 4 * B.Lw * s := Nat.le_mul_of_pos_left s (by omega)
      exact Finset.mem_range.2 (by omega)
    have h4 := Finset.card_le_card hsub
    rw [Finset.card_range] at h4
    exact h4
end Formalism.MainNotions.Inhab

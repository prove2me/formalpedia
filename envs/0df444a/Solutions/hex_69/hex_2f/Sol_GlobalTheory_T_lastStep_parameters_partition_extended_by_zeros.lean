-- Prove2me | solution 1 for GlobalTheory.T.lastStep_parameters_partition_extended_by_zeros
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:03:59.493455+00:00
-- url     : https://prove2.me/submissions/fb262bbc-b6aa-4de2-bc10-a6e31c2b44e9

import Mathlib
import Definitions.hex_42.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LastStepParametersPartitionExtendedByZeros
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_24.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LastStepParametersPartitionExtendedByZerosStatement
import Theorems.hex_65.hex_53.Thm_GlobalTheory_LastStepParam_entry_ge
import Theorems.hex_be.hex_67.Thm_GlobalTheory_LastStepParam_entry_int
import Theorems.hex_e4.hex_1b.Thm_GlobalTheory_LastStepParam_entry_succ
import Theorems.hex_47.hex_49.Thm_GlobalTheory_LastStepParam_mem_parB
import Theorems.hex_2a.hex_fb.Thm_GlobalTheory_LastStepParam_partition
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.Chain GlobalTheory.CompactHowe Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LastStepParam
theorem lastStep_param : ∀ (D : D7) (k : Fin D.R.m) (τ : D.what₂.Tau) (n N : ℕ) (lam : Fin n → ℝ) (ε : Fin n → Bool) (lam' : Fin N → ℝ) (ε' : Fin N → Bool), (k : ℕ) + 1 = D.R.m → n = D.R.r + k * D.R.t → N = n + D.R.t → IsEnum (parB (Ptw D) k τ) lam ε → IsEnum (parB (Ptw D) D.R.m τ) lam' ε' → ε = allPos n ∧ ε' = allPos N ∧ ∃ x₁ x₃ : ℤ, (x₁ : ℚ) = expS D k τ + (n : ℚ) / 2 ∧ (x₃ : ℚ) = -((N : ℚ) / 2 + expT D k τ) ∧ ∃ (hn : n ≤ N) (ν : Fin N → ℕ), Antitone ν ∧ (∀ b : Fin N, n ≤ (b : ℕ) → ν b = 0) ∧ (∀ a, Formalism.QuantumDeterminants.lowK (allPos n) lam a = (x₃ : ℝ) - ν (Fin.castLE hn (Fin.rev a))) ∧ ∀ b, Formalism.QuantumDeterminants.lowK (allPos N) lam' b = -(x₁ : ℝ) - ν (Fin.rev b) := by
  intro D k τ n N lam ε lam' ε' hk hn hN ⟨hl, q, hq, hS⟩ ⟨hl', q', hq', hS'⟩
  subst hN
  obtain ⟨s, hs⟩ := D.R.t_odd
  obtain ⟨m', hm'⟩ := D.R.m_even
  obtain ⟨k', hk'⟩ := D.R.k_even
  obtain ⟨e, he⟩ := (D.hc τ).e_int k
  have hm2 := D.R.two_le_m
  have hkodd : Odd (k : ℕ) := ⟨m' - 1, by omega⟩
  have hkne : ¬ Even (k : ℕ) := Nat.not_even_iff_odd.mpr hkodd
  have hmno : ¬ Odd D.R.m := Nat.not_odd_iff_even.mpr D.R.m_even
  have hnev : Even n := by
    rw [hn]
    refine Odd.add_odd ⟨k' + m' - 1, ?_⟩ (hkodd.mul D.R.t_odd)
    unfold Ranks.r; omega
  obtain ⟨p, hp⟩ := hnev
  have hsQ : (D.R.t : ℚ) = 2 * s + 1 := by exact_mod_cast hs
  have hpQ : (n : ℚ) = 2 * p := by rw [hp]; push_cast; ring
  have A : ∀ x b, (∃ a, (q a, ε a) = (x, b)) ↔ b = true ∧ IsEntry (D.hc τ) k (-x + 1 / 2) := by
    intro x b
    have := mem_parB D k (by omega) τ x b
    rw [hS, if_pos hkodd, sub_neg_eq_add] at this
    simpa using this
  have B : ∀ x b, (∃ a, (q' a, ε' a) = (x, b)) ↔ b = true ∧ IsEntry (D.hc τ) D.R.m (-x) := by
    intro x b
    have := mem_parB D D.R.m (by omega) τ x b
    rw [hS', if_neg hmno, sub_zero] at this
    simpa using this
  have hε : ∀ a, ε a = true := fun a => ((A _ _).mp ⟨a, rfl⟩).1
  have hε' : ∀ a, ε' a = true := fun a => ((B _ _).mp ⟨a, rfl⟩).1
  have hE : ∀ a, IsEntry (D.hc τ) k (-q a + 1 / 2) := fun a => ((A _ _).mp ⟨a, rfl⟩).2
  choose z hz using fun a => entry_int _ _ _ (hE a)
  refine ⟨funext hε, funext hε', -e + p, e - p - s, ?_, ?_, ?_⟩
  · simp only [expS, if_neg hkne, he, hpQ]
    push_cast
    ring
  · simp only [expT, if_neg hkne, he]
    push_cast
    rw [hpQ, hsQ]
    ring
  refine partition e s p (by exact_mod_cast hs) (by omega) z lam hl ?_ ?_ lam' hl' ?_
  · intro a
    have : q a = -(z a : ℚ) + 1 / 2 := by linarith [hz a]
    rw [hq, this]
    push_cast
    ring
  · intro a
    have h1 := entry_ge _ k hk _ (hE a)
    rw [hz, he, hsQ] at h1
    have h2 : -(e : ℚ) + s + 2 ≤ z a := by linarith
    exact_mod_cast h2
  · intro x
    constructor
    · rintro ⟨b, rfl⟩
      rcases (entry_succ _ k hk _).mp ((B _ _).mp ⟨b, rfl⟩).2 with h | ⟨a, ha, h⟩
      · obtain ⟨a, ha⟩ := (A (q' b + 1 / 2) true).mpr ⟨rfl, by convert h using 1; ring⟩
        refine .inl ⟨a, ?_⟩
        have h1 : q a = q' b + 1 / 2 := (Prod.mk.inj ha).1
        have h2 : q' b = -(z a : ℚ) := by linarith [hz a]
        rw [hq', h2]
        push_cast
        ring
      · refine .inr ⟨D.R.t - 1 - a, by omega, ?_⟩
        have h2 : q' b = e - s + a := by rw [he, hsQ] at h; linarith
        have h3 : ((D.R.t - 1 - a : ℕ) : ℤ) = 2 * s - a := by omega
        rw [hq', h2, h3]
        push_cast
        ring
    · rintro (⟨a, rfl⟩ | ⟨c, hc, rfl⟩)
      · obtain ⟨b, hb⟩ := (B (-(z a : ℚ)) true).mpr
          ⟨rfl, (entry_succ _ k hk _).mpr (.inl (by rw [neg_neg, ← hz]; exact hE a))⟩
        refine ⟨b, ?_⟩
        rw [hq', (Prod.mk.inj hb).1]
        push_cast
        ring
      · have h3 : ((D.R.t - 1 - c : ℕ) : ℚ) = 2 * s - c := by
          have : ((D.R.t - 1 - c : ℕ) : ℤ) = 2 * s - c := by omega
          exact_mod_cast this
        obtain ⟨b, hb⟩ := (B ((e : ℚ) + s - c) true).mpr
          ⟨rfl, (entry_succ _ k hk _).mpr (.inr ⟨D.R.t - 1 - c, by omega, by
            rw [h3, he, hsQ]; ring⟩)⟩
        refine ⟨b, ?_⟩
        rw [hq', (Prod.mk.inj hb).1]
        push_cast
        ring
end GlobalTheory.LastStepParam
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.Chain GlobalTheory.CompactHowe Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (k : Fin D.R.m) (τ : D.what₂.Tau) (n N : ℕ) (lam : Fin n → ℝ) (ε : Fin n → Bool) (lam' : Fin N → ℝ) (ε' : Fin N → Bool), (k : ℕ) + 1 = D.R.m → n = D.R.r + k * D.R.t → N = n + D.R.t → IsEnum (parB (Ptw D) k τ) lam ε → IsEnum (parB (Ptw D) D.R.m τ) lam' ε' → ε = allPos n ∧ ε' = allPos N ∧ ∃ x₁ x₃ : ℤ, (x₁ : ℚ) = expS D k τ + (n : ℚ) / 2 ∧ (x₃ : ℚ) = -((N : ℚ) / 2 + expT D k τ) ∧ ∃ (hn : n ≤ N) (ν : Fin N → ℕ), Antitone ν ∧ (∀ b : Fin N, n ≤ (b : ℕ) → ν b = 0) ∧ (∀ a, Formalism.QuantumDeterminants.lowK (allPos n) lam a = (x₃ : ℝ) - ν (Fin.castLE hn (Fin.rev a))) ∧ ∀ b, Formalism.QuantumDeterminants.lowK (allPos N) lam' b = -(x₁ : ℝ) - ν (Fin.rev b) := by
  first | exact @GlobalTheory.LastStepParam.lastStep_param | exact GlobalTheory.LastStepParam.lastStep_param | (intros; apply GlobalTheory.LastStepParam.lastStep_param <;> assumption)

-- Prove2me | solution 1 for CatalyticNC2.near_nc2_in_catalytic_logspace
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T08:00:19.526534+00:00
-- url     : https://prove2.me/submissions/94057fe9-4380-4f16-9ddd-fd02f6f05bbe
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_95.hex_d5.Def_CatalyticNC2_Evaluates
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_4d.hex_86.Def_CMatch_COMP
import Theorems.hex_50.hex_2a.Thm_CatalyticNC2_l1_program_near_nc2
open CatalyticNC2 CatalyticMatching.General CatalyticMatching.Impl

namespace CatalyticNC2.SolNear

theorem encode_length_ge (I : Instance) (h : I.Valid) : 5 ≤ I.encode.length := by
  obtain ⟨ho, _⟩ := h
  simp only [Instance.encode, unary, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil]
  omega

theorem logBudget_le (n : ℕ) (hn : 5 ≤ n) : logBudget n ≤ 2 * Nat.log 2 n := by
  unfold logBudget
  have h1 : Nat.log 2 (n + 2) ≤ Nat.log 2 (n * 2) := Nat.log_mono_right (by omega)
  have h2 : Nat.log 2 (n * 2) = Nat.log 2 n + 1 := Nat.log_mul_base (by norm_num) (by omega)
  have h3 : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
  omega

theorem logBudget_succ_le (n : ℕ) (hn : 5 ≤ n) : logBudget n + 1 ≤ n ^ 2 := by
  unfold logBudget
  have h1 : Nat.log 2 (n + 2) < n + 2 := Nat.log_lt_self 2 (by omega)
  nlinarith

theorem time_le (n A k t t' : ℕ) (hn : 5 ≤ n) (ht : t ≤ n ^ k)
    (ht' : t' ≤ A * (logBudget n + 1) * (t + n + 2)) : t' ≤ n ^ (A + k + 4) := by
  have hA : A ≤ n ^ A := by
    have h1 : A < 2 ^ A := Nat.lt_two_pow_self
    have h2 : 2 ^ A ≤ n ^ A := Nat.pow_le_pow_left (by omega) A
    omega
  have hlb := logBudget_succ_le n hn
  have hk1 : 1 ≤ n ^ k := Nat.one_le_pow _ _ (by omega)
  have h3 : t + n + 2 ≤ n ^ k * n ^ 2 := by nlinarith
  calc t' ≤ A * (logBudget n + 1) * (t + n + 2) := ht'
    _ ≤ n ^ A * n ^ 2 * (n ^ k * n ^ 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul hA hlb) h3
    _ = n ^ (A + k + 4) := by ring

end CatalyticNC2.SolNear

open CatalyticNC2.SolNear in
theorem solution (a : ℕ) :
    ∃ (M : CatalyticMatching.General.Machine) (c : ℕ),
      ∀ I : Instance, I.Valid →
        let n : ℕ := I.encode.length
        I.depthBound * Nat.log 2 (Nat.log 2 n) ≤ a * (Nat.log 2 n) ^ 2 →
        ∀ τ : List Bool, τ.length = n ^ c →
          Evaluates M I.encode τ [I.value] (c * Nat.log 2 n) (n ^ c) := by
  obtain ⟨R, c, e, k, P, hR, hc, hP⟩ := l1_program_near_nc2 a
  obtain ⟨M, A, B, hM⟩ := compileCorrect R c hR hc P
  refine ⟨M, e + A + k + 2 * B + 4, ?_⟩
  intro I hI
  dsimp only
  intro hdepth τ hτ
  have hn : 5 ≤ I.encode.length := encode_length_ge I hI
  have hτ' : I.encode.length ^ e ≤ τ.length := by
    rw [hτ]; exact Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨s', t, hE, hcat, hout, ht⟩ := hP I hI hdepth τ hτ'
  obtain ⟨t', ht', ⟨cfg, hrun, hst, hcc, hco⟩, hwb⟩ := hM I.encode τ s' t hE
  refine ⟨t', ?_, cfg, hrun, hst, by rw [hcc, hcat], by rw [hco, hout], ?_⟩
  · have h1 := time_le I.encode.length A k t t' hn ht ht'
    exact le_trans h1 (Nat.pow_le_pow_right (by omega) (by omega))
  · intro s hs cf hcf
    have h1 := hwb s hs cf hcf
    have h2 := logBudget_le I.encode.length hn
    have h3 : B * logBudget I.encode.length ≤
        (e + A + k + 2 * B + 4) * Nat.log 2 I.encode.length := by nlinarith
    omega

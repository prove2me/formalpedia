-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.Pos.fourier_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:13:17.879675+00:00
-- url     : https://prove2.me/submissions/7b0497a6-cb23-4bcd-8a2b-ec94ec564ccd

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_bd.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositivityStatement
import Theorems.hex_d7.hex_8b.Thm_GlobalTheory_CompanionTheory_Jp_Pos_sum_subgroup
import Theorems.hex_68.hex_b9.Thm_GlobalTheory_CompanionTheory_Jp_Pos_card_pow_sV

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Pos
variable {k : Type} [Field k] [Fintype k] {n : ℕ}
namespace GlobalTheory.CompanionTheory.Jp.Pos
theorem _root_.solution (ψ₀ : AddChar k ℂ) (β : Matrix (Fin n) (Fin n) k) (V W : Submodule k (Fin n → k)) (a : ℕ) :
    ∃ x : ℝ, 0 ≤ x ∧
      (∑ Y : Matrix (Fin n) (Fin n) k, (starRingEnd ℂ) (ψ₀ (Matrix.trace (Y * β))) * (Nat.card (sV V W Y) : ℂ) ^ a) = x ∧
      ((∃ c : Fin a → Fin n → k, (∀ i, c i ∈ V) ∧
        ∀ Y : Matrix (Fin n) (Fin n) k, (∀ i, c i ᵥ* Y ∈ W) → Matrix.trace (Y * β) = 0) → 0 < x) := by
  classical
  set φ : Matrix (Fin n) (Fin n) k → ℂ := fun Y => (starRingEnd ℂ) (ψ₀ (Matrix.trace (Y * β))) with hφdef
  have hφ : ∀ x y, φ (x + y) = φ x * φ y := by
    intro x y
    simp only [hφdef, add_mul, Matrix.trace_add, AddChar.map_add_eq_mul, map_mul]
  have h0 : φ 0 = 1 := by simp [hφdef]
  have hc : ∀ c : Fin a → Fin n → k, ∃ t : ℝ, 0 ≤ t ∧
      (∑ Y : Matrix (Fin n) (Fin n) k, if ∀ i, c i ∈ V ∧ c i ᵥ* Y ∈ W then φ Y else 0) = t ∧
      ((∀ i, c i ∈ V) → (∀ Y : Matrix (Fin n) (Fin n) k, (∀ i, c i ᵥ* Y ∈ W) → Matrix.trace (Y * β) = 0) → 0 < t) := by
    intro c
    by_cases hV : ∀ i, c i ∈ V
    · let Z : AddSubgroup (Matrix (Fin n) (Fin n) k) :=
        { carrier := {Y | ∀ i, c i ᵥ* Y ∈ W}
          add_mem' := fun {x y} hx hy i => by rw [vecMul_add]; exact W.add_mem (hx i) (hy i)
          zero_mem' := fun i => by simp
          neg_mem' := fun {x} hx i => by rw [vecMul_neg]; exact W.neg_mem (hx i) }
      obtain ⟨t, ht, e, hp⟩ := sum_subgroup φ hφ h0 Z
      refine ⟨t, ht, ?_, fun _ hz => hp fun Y hY => ?_⟩
      · rw [← e]
        refine Finset.sum_congr rfl fun Y _ => ?_
        have : (∀ i, c i ∈ V ∧ c i ᵥ* Y ∈ W) ↔ Y ∈ Z :=
          ⟨fun h i => (h i).2, fun h i => ⟨hV i, h i⟩⟩
        simp only [this]
      · simp [hφdef, hz Y hY]
    · refine ⟨0, le_rfl, ?_, fun h => absurd h hV⟩
      push_neg at hV
      obtain ⟨i, hi⟩ := hV
      have : ∀ Y : Matrix (Fin n) (Fin n) k, ¬ ∀ i, c i ∈ V ∧ c i ᵥ* Y ∈ W := fun Y h => hi (h i).1
      simp [this]
  choose t ht0 ht hpos using hc
  refine ⟨∑ c, t c, Finset.sum_nonneg fun c _ => ht0 c, ?_, ?_⟩
  · have : ∀ Y : Matrix (Fin n) (Fin n) k, φ Y * (Nat.card (sV V W Y) : ℂ) ^ a =
        ∑ c : Fin a → Fin n → k, if ∀ i, c i ∈ V ∧ c i ᵥ* Y ∈ W then φ Y else 0 := by
      intro Y
      rw [card_pow_sV, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun Y _ => this Y, Finset.sum_comm]
    push_cast
    exact Finset.sum_congr rfl fun c _ => ht c
  · rintro ⟨c, hV, hz⟩
    exact Finset.sum_pos' (fun c _ => ht0 c) ⟨c, Finset.mem_univ _, hpos c hV hz⟩
end GlobalTheory.CompanionTheory.Jp.Pos

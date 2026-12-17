-- Prove2me | solution 1 for EqTransfers.theorem_7_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T16:51:36.715676+00:00
-- url     : https://prove2.me/submissions/a6396246-e2fe-4f2b-8b59-16dcf81c7189

import Mathlib
import Definitions.hex_9d.hex_15.Def_agt_games
import Definitions.hex_97.hex_a9.Def_EqTransfers_Basic
import Definitions.hex_3a.hex_f9.Def_EqTransfers_Mediated
namespace EqTransfers

open Finset

variable {N : ℕ} {S : Fin N → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Nonempty (S i)]


private def reward (u : Fin N → (∀ j, S j) → ℝ) (i : Fin N)
    (r : ∀ j, S j → ℝ) (s : S i → ℝ) := AGT.expectedPayoff u (Function.update r i s) i

private theorem contReward (u : Fin N → (∀ j, S j) → ℝ) (i : Fin N) :
    Continuous ↿(reward u i) := by
  change Continuous (fun x : (∀ j, S j → ℝ) × (S i → ℝ) =>
    ∑ a : ∀ j, S j, (∏ j, Function.update x.1 i x.2 j (a j)) * u i a)
  apply continuous_finsetSum
  intro a _
  apply Continuous.mul _ continuous_const
  apply continuous_finsetProd
  intro j _
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
    fun_prop
  · simp only [Function.update_of_ne h]
    fun_prop

private theorem bestContinuous (u : Fin N → (∀ j, S j) → ℝ) (i : Fin N) :
    Continuous (fun r => ⨆ σ : {s : S i → ℝ // AGT.IsLottery s}, reward u i r σ.val) := by
  change Continuous (fun r => sSup (Set.range fun σ : stdSimplex ℝ (S i) => reward u i r σ.val))
  simpa only [Set.image_eq_range] using
    (isCompact_stdSimplex ℝ (S i)).continuous_sSup (contReward u i)

end EqTransfers
open EqTransfers Finset
variable {N : ℕ} {S : Fin N → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Nonempty (S i)]
theorem solution (u : Fin N → (∀ i, S i) → ℝ) (hU : IsUnitGame u) :
    (∀ (π : ∀ i, S i → ℝ) (τ : Fin N → ℝ), IsMSETE u π τ →
      (∃ pun : Fin N → (∀ j, S j → ℝ), IsMinimaxPunishment u pun) ∧
        ∀ pun : Fin N → (∀ j, S j → ℝ), IsMinimaxPunishment u pun →
          IsBindingOfferNE u π τ pun) ∧
    ∀ π : ∀ i, S i → ℝ, AGT.IsMixedProfile π →
      ∑ i, indepValue u i ≤ ∑ i, AGT.expectedPayoff u π i →
        ∃ τ : Fin N → ℝ, IsMSETE u π τ := by
  classical
  constructor
  · intro π τ h
    constructor
    · have attain (i : Fin N) : ∃ r, AGT.IsMixedProfile r ∧
          (⨆ s : {s : S i → ℝ // AGT.IsLottery s}, reward u i r s.val) = indepValue u i := by
        have hc : IsCompact {r : ∀ j, S j → ℝ | AGT.IsMixedProfile r} :=
          isCompact_pi_infinite fun j => isCompact_stdSimplex ℝ (S j)
        obtain ⟨r, hr, hm⟩ := hc.exists_isMinOn ⟨π,h.1⟩ (bestContinuous u i).continuousOn
        exact ⟨r, hr, (hm.iInf_eq hr).symm⟩
      choose pun hp hv using attain
      exact ⟨pun, fun i => ⟨hp i, hv i⟩⟩
    · intro pun hp i d hd
      cases d with
      | none => exact le_rfl
      | some σ =>
        have hc : Continuous (reward u i (pun i)) := (contReward u i).comp (continuous_const.prodMk continuous_id)
        have hb := ((isCompact_stdSimplex ℝ (S i)).image hc).bddAbove
        rw [Set.image_eq_range] at hb
        exact (le_ciSup hb (⟨σ, hd σ rfl⟩ : stdSimplex ℝ (S i))).trans
          ((hp i).2.le.trans (h.2.2 i))
  · intro π hπ hw
    let gap := fun i => AGT.expectedPayoff u π i - indepValue u i
    have hg : 0 ≤ ∑ i, gap i := by simpa [gap, sum_sub_distrib] using sub_nonneg.mpr hw
    refine ⟨fun i => gap i - (∑ j, gap j) / N, hπ, ?_, ?_⟩
    · cases N with
      | zero => simp
      | succ n => simp [sum_sub_distrib, nsmul_eq_mul]; field_simp <;> ring
    · intro i
      dsimp [gap]
      linarith [div_nonneg hg (Nat.cast_nonneg (α := ℝ) N)]

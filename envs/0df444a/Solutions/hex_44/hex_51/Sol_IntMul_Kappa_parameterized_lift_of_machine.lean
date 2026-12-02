-- Prove2me | solution 1 for IntMul.Kappa.parameterized_lift_of_machine
-- status  : ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-02T16:04:18.150456+00:00
-- url     : https://prove2.me/submissions/baab17bb-54b8-4f8f-aaea-d05b7b28e718

import Definitions.hex_69.hex_06.Def_IntMul_ParamLift

open IntMul
open IntMul.Kappa

theorem solution (M : MultitapeTM)
    (hMok : ∀ n : ℕ, 1 ≤ n → ∃ T : ℝ, MultipliesAt M n T) :
    ∃ (up : MultitapeTM) (paramTape : Fin up.k),
      paramTape ≠ up.inTape ∧ paramTape ≠ up.outTape ∧
      (∀ p : List Bool, ∀ n : ℕ, 1 ≤ n → ∃ T : ℝ,
        ParamMultipliesAt up paramTape p n T) ∧
      (∀ n : ℕ, ∀ T : ℝ, 1 ≤ n → MultipliesAt M n T →
        ParamMultipliesAt up paramTape [] n T) := by
  let u : MultitapeTM := liftedMachine M
  let τ : Fin u.k := ⟨M.k, by simp [u, liftedMachine]⟩
  have hinval : (u.inTape).val = 0 := by rfl
  have houtval : (u.outTape).val = 1 := by rfl
  have hτin : τ ≠ u.inTape := by
    intro h
    have hv := congrArg Fin.val h
    simp [τ, u, liftedMachine, MultitapeTM.inTape, MultitapeTM.outTape] at hv
    have := M.two_le_k
    omega
  have hτout : τ ≠ u.outTape := by
    intro h
    have hv := congrArg Fin.val h
    simp [τ, u, liftedMachine, MultitapeTM.inTape, MultitapeTM.outTape] at hv
    have := M.two_le_k
    omega
  refine ⟨u, τ, hτin, hτout, ?_, ?_⟩
  · intro p n hn
    rcases hMok n hn with ⟨T, hT⟩
    refine ⟨T, ?_⟩
    intro x y hx hy
    rcases hT x y hx hy with ⟨t, ht, hhalt⟩
    exact ⟨t, ht, param_of_multiplies M p x y t (bin (2 * n) (val x * val y)) hhalt⟩
  · intro n T hn hT
    intro x y hx hy
    rcases hT x y hx hy with ⟨t, ht, hhalt⟩
    exact ⟨t, ht, param_of_multiplies M [] x y t (bin (2 * n) (val x * val y)) hhalt⟩


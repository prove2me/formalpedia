-- Prove2me | solution 1 for PvsNP.dimension_le_sum_of_complete_readouts
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T20:26:36.562791+00:00
-- url     : https://prove2.me/submissions/716fe51f-75b8-4194-8478-801ddf8319a0

import Mathlib

set_option autoImplicit false

theorem solution {F V Key : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Fintype Key]
    {W : Key → Type*} [∀ k, AddCommGroup (W k)] [∀ k, Module F (W k)]
    (readout : ∀ k, V →ₗ[F] W k)
    (complete : ∀ v, (∀ k, readout k v = 0) → v = 0) :
    Module.finrank F V ≤ ∑ k, Module.finrank F ((readout k).range) := by
  let tuple : V →ₗ[F] (∀ k, (readout k).range) :=
    LinearMap.pi (fun k => (readout k).rangeRestrict)
  have injective : Function.Injective tuple := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro v vanished
    apply complete v
    intro k
    exact congrArg Subtype.val (congrFun vanished k)
  have dim := LinearMap.finrank_le_finrank_of_injective injective
  exact dim.trans_eq (Module.finrank_pi_fintype F)

#print axioms solution

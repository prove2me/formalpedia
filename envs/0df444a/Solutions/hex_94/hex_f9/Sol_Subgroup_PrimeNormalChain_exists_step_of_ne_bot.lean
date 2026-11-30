-- Prove2me | solution 1 for Subgroup.PrimeNormalChain.exists_step_of_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:36:14.07449+00:00
-- url     : https://prove2.me/submissions/59da82ea-fa26-4151-927a-d69143bddc27

module
public import Mathlib.GroupTheory.IndexNormal
public import Definitions.hex_b0.hex_1b.Def_Erdos274_FiniteGroup_PrimeNormalChain

set_option autoImplicit true
@[expose] public section
public section
open Subgroup
universe u v
open Subgroup.PrimeNormalChain
namespace Subgroup.PrimeNormalChain
theorem _root_.solution {G : Type u} [Group G] {H : Subgroup G}
    (c : PrimeNormalChain H) (h : H ≠ ⊥) :
    ∃ K, K ≤ H ∧ (K.subgroupOf H).Normal ∧ (K.relIndex H).Prime ∧
      PrimeNormalChain K := by
  cases c with
  | bot => exact absurd rfl h
  | step hKH hnormal hprime tail => exact ⟨_, hKH, hnormal, hprime, tail⟩
end Subgroup.PrimeNormalChain

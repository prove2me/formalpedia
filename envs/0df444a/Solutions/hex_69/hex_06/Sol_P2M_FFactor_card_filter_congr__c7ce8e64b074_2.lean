-- Prove2me | solution 2 for P2M_FFactor_card_filter_congr__c7ce8e64b074
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:20:57.289943+00:00
-- url     : https://prove2.me/submissions/d924f173-3cdf-4046-aae5-28c6295a3a6f

module
public import Mathlib
public import Definitions.hex_d1.hex_46.Def_FFactorLib_FFactorDefs
public import Definitions.hex_8a.hex_07.Def_FFactorLib_FFactorSuff
public import Definitions.hex_54.hex_6c.Def_FFactorLib_FFactorCount
set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph Classical
open FFactor
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {f : V → ℕ}
  {U : Set (GV G f)}
theorem solution {α : Type*} [Fintype α] (p q : α → Prop) [DecidablePred p]
    [DecidablePred q] (h : ∀ a, p a ↔ q a) : #{a | p a} = #{a | q a} := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop

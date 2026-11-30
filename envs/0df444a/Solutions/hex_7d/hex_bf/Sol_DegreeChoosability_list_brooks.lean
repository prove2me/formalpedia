-- Prove2me | solution 1 for DegreeChoosability.list_brooks
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:20:05.921425+00:00
-- url     : https://prove2.me/submissions/02abea2d-ec23-48f2-8480-06270609af46

module
public import Mathlib
public import Definitions.hex_3a.hex_ad.Def_BrooksLib_Brooks
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Definitions.hex_ba.hex_5b.Def_Brooks_Solution
public import Theorems.hex_16.hex_39.Thm_ErdosRubinTaylor_list_brooks


set_option autoImplicit true
@[expose] public section
public section
open SimpleGraph
open DegreeChoosability
open GraphBlocks
variable {V : Type*} [Fintype V]
namespace DegreeChoosability
theorem _root_.solution {Color : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hK : G ≠ ⊤) (hC : ∀ n, Odd n → IsEmpty (G ≃g cycleGraph n))
    (L : V → Finset Color) (hL : ∀ v, G.maxDegree ≤ (L v).card) :
    ∃ f : V → Color, (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v :=
  ErdosRubinTaylor.list_brooks G hconn hK hC L hL
end DegreeChoosability

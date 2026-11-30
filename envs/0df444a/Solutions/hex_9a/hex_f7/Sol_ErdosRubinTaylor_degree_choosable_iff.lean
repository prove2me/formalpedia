-- Prove2me | solution 1 for ErdosRubinTaylor.degree_choosable_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:06:29.25929+00:00
-- url     : https://prove2.me/submissions/a0fb56f7-e3d1-4c4b-8206-aee6037de69a

module
public import Mathlib
public import Definitions.hex_16.hex_92.Def_ChoosabilityLib_ERTChoosable
public import Definitions.hex_6c.hex_53.Def_ChoosabilityLib_ERTGallai
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Theorems.hex_cb.hex_6b.Thm_ErdosRubinTaylor_gallai_univ_of_not
public import Theorems.hex_59.hex_7b.Thm_ErdosRubinTaylor_bad_lists
public import Theorems.hex_05.hex_7e.Thm_ErdosRubinTaylor_choosable_of_not_gallai
public import Theorems.hex_3e.hex_0d.Thm_ErdosRubinTaylor_dIn_univ
public import Theorems.hex_87.hex_0c.Thm_ErdosRubinTaylor_sconn_univ


set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open ErdosRubinTaylor
variable {V : Type*} [Fintype V]
namespace ErdosRubinTaylor
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    (∀ L : V → Finset ℕ, (∀ v, G.degree v ≤ (L v).card) →
        ∃ f : V → ℕ, (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v) ↔
      ∃ S : Set V, 3 ≤ S.ncard ∧ (∀ x ∈ S, (G.induce (S \ {x})).Connected) ∧
        ¬ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y) ∧
        ∀ n, Odd n → IsEmpty (G.induce S ≃g cycleGraph n) := by
  constructor
  · intro hDC
    by_contra hno
    obtain ⟨L, hL, hbad⟩ :=
      bad_lists G _ Set.univ rfl (sconn_univ hconn) (gallai_univ_of_not G hno)
    obtain ⟨f, hf1, hf2⟩ := hDC L (fun v => by rw [← dIn_univ]; exact hL v trivial)
    exact hbad ⟨f, fun v _ => hf1 v, fun u _ v _ h => hf2 u v h⟩
  · rintro ⟨S, h3, h2, hK, hC⟩ L hL
    exact choosable_of_not_gallai G hconn S h3 h2 hK hC L hL
end ErdosRubinTaylor

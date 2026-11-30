-- Prove2me | solution 1 for Montgomery.Dense.card_univ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:52:49.010923+00:00
-- url     : https://prove2.me/submissions/3f201b6a-645c-4511-89f7-ea7513abcb8c

module
public import Definitions.hex_7d.hex_2a.Def_Montgomery_Move
public import Definitions.hex_01.hex_51.Def_Montgomery_MoveAll

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
namespace Dense
theorem _root_.solution {n : ℕ} {δ : ℝ} (hD : Dense G part n δ) : Fintype.card V = r * n := by
  rw [← Finset.card_univ,
    card_eq_sum_card_fiberwise (f := part) (t := univ) (fun _ _ => mem_univ _)]
  have h : ∀ i, #({a | part a = i} : Finset V) = n := hD.card_part
  rw [sum_congr rfl fun i _ => h i, sum_const,
    Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
end Dense
end Montgomery

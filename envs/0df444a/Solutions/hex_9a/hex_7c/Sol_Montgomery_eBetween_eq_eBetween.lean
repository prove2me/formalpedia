-- Prove2me | solution 1 for Montgomery.eBetween_eq_eBetween
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:02:51.703441+00:00
-- url     : https://prove2.me/submissions/53d95af0-280c-4d79-a98e-80b568f76bc6

module
public import Definitions.hex_c5.hex_66.Def_Montgomery_Clique
public import Definitions.hex_90.hex_63.Def_Montgomery_Main
public import Theorems.hex_06.hex_cf.Thm_Montgomery_eBetween_comm
public import Theorems.hex_c0.hex_df.Thm_Montgomery_eBetween_eq_of_divisible

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution (hdiv : Divisible G part) {i j i' j' : Fin r} (hij : i ≠ j)
    (hij' : i' ≠ j') : eBetween G part i j = eBetween G part i' j' := by
  have key : ∀ a b c : Fin r, a ≠ b → a ≠ c → eBetween G part a b = eBetween G part a c :=
    fun a b c hb hc => eBetween_eq_of_divisible hdiv (Ne.symm hb) (Ne.symm hc)
  by_cases h1 : i = i'
  · subst h1
    exact key _ _ _ hij hij'
  · rw [key i j i' hij h1, eBetween_comm, key i' i j' (Ne.symm h1) hij']
end Montgomery

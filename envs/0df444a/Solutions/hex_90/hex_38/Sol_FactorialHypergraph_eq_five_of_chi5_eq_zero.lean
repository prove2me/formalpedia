-- Prove2me | solution 1 for FactorialHypergraph.eq_five_of_chi5_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:34:32.212131+00:00
-- url     : https://prove2.me/submissions/0839a154-9503-4783-9bb9-789c6c94e649

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond

set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction
namespace FactorialHypergraph
theorem _root_.solution {p : ℕ} (hp : p.Prime) (h : chi5 p = 0) : p = 5 := by
  have hmod : p % 5 = 0 := by
    unfold chi5 at h
    split_ifs at h with h1 h2
    · norm_num at h
    · norm_num at h
    · omega
  have hdvd : (5 : ℕ) ∣ p := Nat.dvd_of_mod_eq_zero hmod
  exact ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp hdvd).symm
end FactorialHypergraph

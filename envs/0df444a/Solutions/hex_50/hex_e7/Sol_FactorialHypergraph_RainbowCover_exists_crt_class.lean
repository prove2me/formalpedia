-- Prove2me | solution 1 for FactorialHypergraph.RainbowCover.exists_crt_class
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:24:09.428232+00:00
-- url     : https://prove2.me/submissions/82044e33-62e7-4156-aec9-2c6ece383263

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover
import Theorems.hex_63.hex_36.Thm_FactorialHypergraph_RainbowCover_modulus_eq_prod
import Theorems.hex_c7.hex_bb.Thm_FactorialHypergraph_RainbowCover_not_dvd_res
import Theorems.hex_31.hex_3e.Thm_FactorialHypergraph_RainbowCover_pairwise_coprime

set_option autoImplicit true
open FactorialHypergraph
open Finset
variable {L : ℕ}
open FactorialHypergraph.RainbowCover
namespace FactorialHypergraph.RainbowCover
theorem _root_.solution (C : RainbowCover L) :
    ∃ A : ℕ, (∀ q ∈ C.Q, A ≡ C.res q [MOD q]) ∧ Nat.Coprime A C.modulus := by
  obtain ⟨A, hA⟩ := Nat.chineseRemainderOfFinset C.res id C.Q
    (fun q hq => (C.prime_mem q hq).pos.ne') C.pairwise_coprime
  refine ⟨A, hA, ?_⟩
  rw [modulus_eq_prod, Nat.coprime_prod_right_iff]
  intro q hq
  have hp := C.prime_mem q hq
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
  intro hdvd
  refine C.not_dvd_res hq ?_
  have h0 : A ≡ 0 [MOD q] := (Nat.modEq_zero_iff_dvd).mpr hdvd
  exact (Nat.modEq_zero_iff_dvd).mp ((hA q hq).symm.trans h0)
end FactorialHypergraph.RainbowCover

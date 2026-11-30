-- Prove2me | solution 1 for PeterfalviProblem.Witness.s_not_normalizes_U
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:47:13.297897+00:00
-- url     : https://prove2.me/submissions/d709eebb-cae3-4f8f-a701-0ecec26f3961

import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_10.hex_42.Def_PeterfalviProblem_Basic_Witness
import Theorems.hex_8d.hex_00.Thm_PeterfalviProblem_eq_one_of_conj_primeLineGenerator_mem
import Theorems.hex_4c.hex_ca.Thm_PeterfalviProblem_exists_normOneUnit_ne_one


set_option autoImplicit false
open PeterfalviProblem
open scoped Pointwise
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
open PeterfalviProblem.Witness
namespace PeterfalviProblem.Witness
theorem _root_.solution (data : Witness p q G) :
    data.s ∉ Subgroup.normalizer (data.U : Set G) := by
  intro hsN
  obtain ⟨u, hu⟩ := exists_normOneUnit_ne_one p q data.q_prime.one_lt
  have huU : data.sigma (SemidirectProduct.inr u) ∈ data.U := by
    rw [← data.sigma_U_eq_U]
    exact ⟨SemidirectProduct.inr u, ⟨u, rfl⟩, rfl⟩
  have hconj : data.s * data.sigma (SemidirectProduct.inr u) * data.s⁻¹ ∈ data.U :=
    (Subgroup.mem_normalizer_iff.mp hsN _).mp huU
  rw [← data.sigma_U_eq_U] at hconj
  obtain ⟨h, hhU, hh⟩ := hconj
  have hh' : h = primeLineGenerator p q * SemidirectProduct.inr u * (primeLineGenerator p q)⁻¹ :=
    data.sigma_injective (by rw [hh, s, map_mul, map_mul, map_inv])
  exact hu (eq_one_of_conj_primeLineGenerator_mem p q u (hh' ▸ hhU))
end PeterfalviProblem.Witness

-- Prove2me | solution 1 for FactorialHypergraph.sum_factorization_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:54:03.678138+00:00
-- url     : https://prove2.me/submissions/99900750-405c-48e7-baea-36f6df766205

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Theorems.hex_35.hex_a1.Thm_FactorialHypergraph_fq_pos
import Theorems.hex_92.hex_f1.Thm_FactorialHypergraph_fq_mono
import Theorems.hex_ac.hex_fe.Thm_FactorialHypergraph_card_dvd_fq_le_rootCount

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {p : ℕ} (hp : p.Prime) (hp5 : p ≠ 5) (N : ℕ) (E : Finset ℕ)
    (hE : E ⊆ Finset.Icc 1 N) :
    ∑ i ∈ E, (fq i).factorization p ≤ rootCount p * (N / (p - 1) + Nat.log p (fq N)) := by
  classical
  set b : ℕ := Nat.log p (fq N) + 1 with hb
  have hcard : ∀ i ∈ E,
      (fq i).factorization p = ((Finset.Ico 1 b).filter (fun a => p ^ a ∣ fq i)).card := by
    intro i hi
    have hiN : i ≤ N := (Finset.mem_Icc.mp (hE hi)).2
    have hlt : fq i < p ^ b :=
      lt_of_le_of_lt (fq_mono hiN) (Nat.lt_pow_succ_log_self hp.one_lt (fq N))
    exact Nat.factorization_eq_card_pow_dvd_of_lt hp (fq_pos i) hlt
  rw [Finset.sum_congr rfl hcard]
  have hswap : ∑ i ∈ E, ((Finset.Ico 1 b).filter (fun a => p ^ a ∣ fq i)).card
      = ∑ a ∈ Finset.Ico 1 b, (E.filter (fun i => p ^ a ∣ fq i)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap, mul_comm]
  calc ∑ a ∈ Finset.Ico 1 b, (E.filter (fun i => p ^ a ∣ fq i)).card
      ≤ ∑ a ∈ Finset.Ico 1 b, (N / p ^ a + 1) * rootCount p :=
        Finset.sum_le_sum fun a ha =>
          card_dvd_fq_le_rootCount hp hp5 (Finset.mem_Ico.mp ha).1 N E hE
    _ = ((∑ a ∈ Finset.Ico 1 b, N / p ^ a) + Nat.log p (fq N)) * rootCount p := by
        rw [← Finset.sum_mul]
        congr 1
        rw [Finset.sum_add_distrib]
        simp [hb, Nat.card_Ico]
    _ ≤ (N / (p - 1) + Nat.log p (fq N)) * rootCount p := by
        have := Nat.geom_sum_Ico_le hp.two_le N b
        exact Nat.mul_le_mul_right _ (by omega)
end FactorialHypergraph

-- Prove2me | solution 1 for TolProdTest.theorem_3_4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:45:59.623135+00:00
-- url     : https://prove2.me/submissions/93d084ab-32c7-42ed-b2b7-967e31d3db25
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_d4.hex_07.Def_TolProdTest_fC
import Definitions.hex_ff.hex_43.Def_TolProdTest_zk
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator

import Theorems.hex_74.hex_70.Thm_TolProdTest_lemma_3_6

set_option autoImplicit false

open Matrix

open TolProdTest
/-- **Theorem 3.4 (blockwise spectral projection)**, Bao, Helsen, Nguyen, *Fully tolerant product state testing and closest product state learning*, arXiv:2610.01979 (version of October 1st 2026, sha256 9e43ab25…), p.13: "Let n ≥ 1, d ≥ 2, and ρ ∈ D((C^d)^{⊗n}). For
integers q, k ≥ 1 and R ≥ 2, Z_k(ρ)^{1/k} ≤ dim Sym^k(C^R)^{q/k} F_q(ρ) + (q/R) dim Sym^k(C^R)^{1/k}, (47) where
dim Sym^k(C^R) = (k+R−1 choose k)." -/
theorem solution {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (ρ : Matrix (Config n d) (Config n d) ℂ)
    (hρ : WildeQIT.IsDensityOperator ρ) (q k R : ℕ) (hq : 1 ≤ q) (hk1 : 1 ≤ k) (hR : 2 ≤ R) :
    zk ρ k ^ ((1 : ℝ) / k) ≤
      (Nat.choose (k + R - 1) k : ℝ) ^ ((q : ℝ) / k) * fq q ρ +
        (q : ℝ) / R * (Nat.choose (k + R - 1) k : ℝ) ^ ((1 : ℝ) / k) := by 
  haveI : Nonempty (Fin n → Fin q) := ⟨fun _ => ⟨0, hq⟩⟩
  obtain ⟨C, hC⟩ := exists_eq_ciInf_of_finite (f := fun C : Fin n → Fin q => fC C ρ)
  have hfq : fC C ρ = fq q ρ := hC
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := TolProdTest.lemma_3_6 hn hd C R k hR hk1 ρ hρ
  calc zk ρ k ^ ((1 : ℝ) / k) ≤ zkC C ρ k ^ ((1 : ℝ) / k) := h1
    _ ≤ zkC C (omegaHi C R ρ q) k ^ ((1 : ℝ) / k) +
          ∑ c : Fin q, zkC C (omegaLo C R ρ c) k ^ ((1 : ℝ) / k) := h2
    _ ≤ (Nat.choose (k + R - 1) k : ℝ) ^ ((q : ℝ) / k) * fC C ρ +
          ∑ _c : Fin q, (Nat.choose (k + R - 1) k : ℝ) ^ ((1 : ℝ) / k) / R :=
        add_le_add h3 (Finset.sum_le_sum fun c _ => h4 c)
    _ = (Nat.choose (k + R - 1) k : ℝ) ^ ((q : ℝ) / k) * fq q ρ +
          (q : ℝ) / R * (Nat.choose (k + R - 1) k : ℝ) ^ ((1 : ℝ) / k) := by
        rw [hfq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

-- Prove2me | solution 2 for TolProdTest.theorem_3_4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:31:04.336945+00:00
-- url     : https://prove2.me/submissions/4306d71f-dfe8-4205-966e-ea034963005d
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

theorem solution {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (ρ : Matrix (Config n d) (Config n d) ℂ)
    (hρ : WildeQIT.IsDensityOperator ρ) (q k R : ℕ) (hq : 1 ≤ q) (hk1 : 1 ≤ k) (hR : 2 ≤ R) :
    zk ρ k ^ ((1 : ℝ) / k) ≤
      (Nat.choose (k + R - 1) k : ℝ) ^ ((q : ℝ) / k) * fq q ρ +
        (q : ℝ) / R * (Nat.choose (k + R - 1) k : ℝ) ^ ((1 : ℝ) / k) := by
  set D := (Nat.choose (k + R - 1) k : ℝ) with hD
  have hD1 : (1 : ℝ) ≤ D := by
    rw [hD]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hDq : 0 < D ^ ((q : ℝ) / k) := Real.rpow_pos_of_pos (by linarith) _
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  -- the bound for every coloring
  have hC : ∀ C : Fin n → Fin q, zk ρ k ^ ((1 : ℝ) / k) ≤
      D ^ ((q : ℝ) / k) * fC C ρ + (q : ℝ) / R * D ^ ((1 : ℝ) / k) := by
    intro C
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := lemma_3_6 hn hd C R k hR hk1 ρ hρ
    have h5 : ∑ c : Fin q, zkC C (omegaLo C R ρ c) k ^ ((1 : ℝ) / k) ≤
        ∑ _c : Fin q, D ^ ((1 : ℝ) / k) / R := Finset.sum_le_sum (fun c _ => h4 c)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
    have h6 : (q : ℝ) * (D ^ ((1 : ℝ) / k) / R) = (q : ℝ) / R * D ^ ((1 : ℝ) / k) := by ring
    linarith
  -- pass to the infimum over colorings
  haveI : Nonempty (Fin n → Fin q) := ⟨fun _ => ⟨0, by omega⟩⟩
  have hinf : (zk ρ k ^ ((1 : ℝ) / k) - (q : ℝ) / R * D ^ ((1 : ℝ) / k)) / D ^ ((q : ℝ) / k) ≤
      fq q ρ := by
    apply le_ciInf
    intro C
    rw [div_le_iff₀ hDq]
    have := hC C
    linarith
  rw [div_le_iff₀ hDq] at hinf
  linarith

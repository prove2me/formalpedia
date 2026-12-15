-- Prove2me | solution 1 for OracleDistill.corollary_36_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T13:43:04.283835+00:00
-- url     : https://prove2.me/submissions/7095361b-03b5-4535-b961-c30b4b2c36bd

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_f6.hex_c5.Def_OracleDistill_Protocol
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill in
theorem OD361_card_weight_eq {n : ℕ} (j : ℕ) :
    (Finset.univ.filter fun a : Bits n => weight a = j).card = n.choose j := by
  have hc : n.choose j = (Finset.powersetCard j (Finset.univ : Finset (Fin n))).card := by simp
  rw [hc]
  refine Finset.card_nbij' (fun a => Finset.univ.filter fun i => a i = true)
    (fun s i => decide (i ∈ s)) ?_ ?_ ?_ ?_
  · intro a ha
    have ha' : weight a = j := by simpa using ha
    simpa [Finset.mem_powersetCard, weight] using ha'
  · intro s hs
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hs
    simp only [Finset.coe_filter, Finset.mem_univ, true_and]
    show weight _ = j
    simp only [weight, decide_eq_true_eq, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact hs.2
  · intro a _; funext i; simp
  · intro s _; ext i; simp

open OracleDistill in
theorem OD361_card_Kr (n r : ℕ) : Fintype.card (Kr n r) = Mr n r := by
  rw [Fintype.card_subtype, Mr,
    Finset.card_eq_sum_card_fiberwise (f := weight) (t := Finset.range (r + 1))
      (fun a ha => by simpa [Nat.lt_succ_iff] using ha)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← OD361_card_weight_eq j, Finset.filter_filter]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rw [h]; simpa [Nat.lt_succ_iff] using hj

theorem OD361_neg_one_sq (k : ℕ) : ((-1 : ℝ) ^ k) * (-1 : ℝ) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

open OracleDistill in
theorem OD361_bound {n : ℕ} (r : ℕ) (Θ : Bits n → ℂ) (hE : EOC Θ r) (z : Bits n) :
    ‖Θ z‖ ^ 2 ≤ 1 / (Mr n r : ℝ) := by
  have hE' : ∀ a b : Kr n r, ∑ y, (-1 : ℝ) ^ dotB a.1 y * (-1 : ℝ) ^ dotB b.1 y * ‖Θ y‖ ^ 2 =
      if a = b then 1 else 0 := by
    intro a b
    have h := hE a.1 b.1 a.2 b.2
    have h2 : ((∑ y, (-1 : ℝ) ^ dotB a.1 y * (-1 : ℝ) ^ dotB b.1 y * ‖Θ y‖ ^ 2 : ℝ) : ℂ) =
        ((if a = b then 1 else 0 : ℝ) : ℂ) := by
      simp only [← Subtype.ext_iff] at h
      rw [apply_ite (fun x : ℝ => (x : ℂ)), Complex.ofReal_one, Complex.ofReal_zero, ← h]
      simp only [ip, zStr, diagonal_mul_diagonal, mulVec_diagonal, sgn]
      push_cast
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Complex.conj_mul', ← Complex.star_def]
      ring
    exact_mod_cast h2
  set M : ℝ := (Fintype.card (Kr n r) : ℝ) with hM
  have hMr : (Mr n r : ℝ) = M := by rw [hM, OD361_card_Kr]
  have h0r : weight (fun _ : Fin n => false) ≤ r := by simp [weight]
  have hM1 : 1 ≤ M := by
    rw [hM]; exact_mod_cast Fintype.card_pos_iff.mpr (⟨⟨_, h0r⟩⟩ : Nonempty (Kr n r))
  set s : Kr n r → ℝ := fun a => (-1 : ℝ) ^ dotB a.1 z with hs
  set S : Bits n → ℝ := fun y => ∑ a, s a * (-1 : ℝ) ^ dotB a.1 y with hS
  have hss : ∑ a, s a * s a = M := by simp [hs, OD361_neg_one_sq, hM]
  have hSz : S z = M := hss
  have hsum : ∑ y, S y ^ 2 * ‖Θ y‖ ^ 2 = M := by
    calc ∑ y, S y ^ 2 * ‖Θ y‖ ^ 2 = ∑ a, ∑ b, s a * s b *
          ∑ y, (-1 : ℝ) ^ dotB a.1 y * (-1 : ℝ) ^ dotB b.1 y * ‖Θ y‖ ^ 2 := by
          simp only [hS, sq, Finset.sum_mul, Finset.mul_sum]
          conv_lhs => rw [Finset.sum_comm]; enter [2, a]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          refine Finset.sum_congr rfl fun b _ => ?_
          refine Finset.sum_congr rfl fun y _ => ?_
          ring
      _ = ∑ a, s a * s a := by simp [hE', mul_ite]
      _ = M := hss
  have hle : S z ^ 2 * ‖Θ z‖ ^ 2 ≤ M := hsum ▸ Finset.single_le_sum
    (f := fun y => S y ^ 2 * ‖Θ y‖ ^ 2) (fun y _ => by positivity) (Finset.mem_univ z)
  rw [hSz] at hle
  rw [hMr, le_div_iff₀ (by linarith)]
  nlinarith [sq_nonneg (‖Θ z‖)]

theorem solution {n : ℕ} (r : ℕ) :
    (∀ Θ : OracleDistill.Bits n → ℂ, OracleDistill.EOC Θ r → ∀ z : OracleDistill.Bits n,
      ‖Θ z‖ ^ 2 ≤ 1 / (OracleDistill.Mr n r : ℝ)) ∧
    (∀ Θq : OracleDistill.Bits n → OracleDistill.Bits n → ℂ, (∀ x, OracleDistill.EOC (Θq x) r) →
      (⨅ x : OracleDistill.Bits n, ‖Θq x x‖ ^ 2) ≤ 1 / (OracleDistill.Mr n r : ℝ)) := by
  refine ⟨fun Θ hE z => OD361_bound r Θ hE z, fun Θq hE => ?_⟩
  exact (ciInf_le ⟨0, by rintro _ ⟨x, rfl⟩; positivity⟩ (fun _ => false)).trans
    (OD361_bound r _ (hE _) _)

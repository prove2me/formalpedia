-- Prove2me | solution 1 for GlobalTheory.K5.OkBasis.exists_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:49:40.827698+00:00
-- url     : https://prove2.me/submissions/79a5bf6a-64f7-4ca6-a9ca-d3c9ed1d24ed

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_bc.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGaloisInvariantValuationIntegersEqIntegral
import Definitions.hex_93.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralBasisOfIntegralAlgebraicElements

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups NNReal
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.OkBasis
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0)
namespace GlobalTheory.K5.OkBasis
theorem _root_.solution (φ : ℤ_[p] →+* L) (hφ : ∀ z, v (φ z) ≤ 1) (h1 : v (p : L) < 1) {ι : Type} [Fintype ι]
    (b : ι → L) (hb : ∀ i, v (b i) ≤ 1)
    (h : ∀ x, v x ≤ 1 → ∃ (l : ι → ℤ_[p]) (y : L), v y ≤ 1 ∧ x = ∑ i, b i * φ (l i) + p * y)
    (x : L) (hx : v x ≤ 1) : ∃ l : ι → ℤ_[p], x = ∑ i, b i * φ (l i) := by
  have hk : ∀ k : ℕ, ∃ (l : ι → ℤ_[p]) (y : L), v y ≤ 1 ∧ x = ∑ i, b i * φ (l i) + p ^ k * y := by
    intro k
    induction k with
    | zero => exact ⟨0, x, hx, by simp⟩
    | succ k ih =>
      obtain ⟨l, y, hy, rfl⟩ := ih
      obtain ⟨l', y', hy', rfl⟩ := h y hy
      refine ⟨fun i => l i + p ^ k * l' i, y', hy', ?_⟩
      simp only [map_add, map_mul, map_pow, map_natCast, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      rw [add_assoc, pow_succ, mul_assoc]
      congr 2
      exact Finset.sum_congr rfl fun i _ => by ring
  choose l y hy hxl using hk
  obtain ⟨a, ψ, hψ, hlim⟩ := CompactSpace.tendsto_subseq l
  refine ⟨a, ?_⟩
  have hle : ∀ k : ℕ, v (x - ∑ i, b i * φ (a i)) ≤ v (p : L) ^ k := by
    intro k
    have hpos : (0 : ℝ) < (p : ℝ) ^ (-(k : ℤ)) := zpow_pos (by exact_mod_cast hp.out.pos) _
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim _ hpos
    have hn := hN (max N k) (le_max_left _ _)
    set n := ψ (max N k) with hndef
    have hkn : k ≤ n := (le_max_right N k).trans (hψ.id_le _)
    have hd : ∀ i, ∃ w, l n i - a i = w * p ^ k := fun i => by
      have h2 : ‖l n i - a i‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
        rw [← dist_eq_norm]
        exact (dist_le_pi_dist (l n) a i).trans hn.le
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ k).1 h2)
      exact ⟨w, hw.symm⟩
    choose w hw using hd
    have he : x - ∑ i, b i * φ (a i) = (∑ i, b i * φ (w i) + p ^ (n - k) * y n) * p ^ k := by
      rw [add_mul, Finset.sum_mul, mul_right_comm, ← pow_add, Nat.sub_add_cancel hkn]
      conv_lhs => rw [hxl n]
      rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_sub, ← map_sub, hw, map_mul, map_pow, map_natCast, mul_assoc]
    rw [he, map_mul, map_pow]
    refine mul_le_of_le_one_left' (v.map_add_le (v.map_sum_le fun i _ => ?_) ?_)
    · rw [map_mul]; exact mul_le_one' (hb i) (hφ _)
    · rw [map_mul, map_pow]; exact mul_le_one' (pow_le_one' h1.le _) (hy n)
  have h0 := ge_of_tendsto' (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h1) hle
  exact sub_eq_zero.1 ((Valuation.zero_iff v).1 (le_antisymm h0 zero_le))
end GlobalTheory.K5.OkBasis

-- Prove2me | solution 1 for GroundTheory.FunctionField.Place.sum_ord_mul_deg_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T18:52:49.492176+00:00
-- url     : https://prove2.me/submissions/88b9cd85-fbf0-4643-a750-7c195c8afb9c

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
import Definitions.hex_0a.hex_a5.Def_GroundTheory_FunctionField_ValuationAevalSubCoeffZeroLe
import Theorems.hex_9f.hex_bf.Thm_GroundTheory_FunctionField_exists_eq_zpow_mul_of_mem_adjoin
import Theorems.hex_22.hex_b7.Thm_GroundTheory_FunctionField_Place_valuation_mul_aeval_div_le
import Theorems.hex_bf.hex_8c.Thm_GroundTheory_FunctionField_Place_eq_zero_of_valuation_sum_le
import Theorems.hex_16.hex_e8.Thm_GroundTheory_FunctionField_Place_exists_lift_basis
import Theorems.hex_04.hex_00.Thm_GroundTheory_FunctionField_Place_exists_approx
import Theorems.hex_c1.hex_70.Thm_GroundTheory_FunctionField_Place_exists_ord_eq_one
import Theorems.hex_9b.hex_fb.Thm_GroundTheory_FunctionField_Place_ne_zero_of_ord_ne_zero
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_25.hex_91.Thm_GroundTheory_FunctionField_Place_valuation_eq_exp_neg_ord
import Theorems.hex_98.hex_95.Thm_P2M_GroundTheory_FunctionField_Place_valuation_algebraMap__1215bcdcaa8c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.FunctionField
open Polynomial
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
open GroundTheory.FunctionField.Place
variable [IsFunctionField k K]
namespace GroundTheory.FunctionField.Place
theorem _root_.solution {x : K} (hx : Transcendental k x) (S : Finset (Place k K))
    (hS : ∀ v ∈ S, 0 < v.ord x) :
    ∑ v ∈ S, (v.ord x).toNat * v.deg ≤ Module.finrank (IntermediateField.adjoin k {x}) K := by
  classical
  have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ isAlgebraic_zero)
  have := finiteDimensional_adjoin hx
  choose s hs1 hs using fun v : Place k K => v.exists_lift_basis
  choose π hπ using fun v : Place k K => v.exists_ord_eq_one
  have hπ0 : ∀ v : Place k K, π v ≠ 0 := fun v => v.ne_zero_of_ord_ne_zero (by rw [hπ]; norm_num)
  have hπv : ∀ v : Place k K, v.valuation (π v) = WithZero.exp (-1) := fun v => by
    rw [v.valuation_eq_exp_neg_ord (hπ0 v), hπ]
  have hxv : ∀ v : Place k K, v.valuation x = WithZero.exp (-v.ord x) :=
    fun v => v.valuation_eq_exp_neg_ord hx0
  have hx1 : ∀ v ∈ S, v.valuation x < 1 := fun v hv => by
    rw [hxv, ← WithZero.exp_zero, WithZero.exp_lt_exp]; have := hS v hv; omega
  choose y hy using fun (v : Place k K) (a : ℕ) (α : Fin v.deg) =>
    exists_approx S (fun w => if w = v then π v ^ a * s v α else 0) (fun w => w.ord x)
  let ι := Σ v : S, Fin (v.1.ord x).toNat × Fin v.1.deg
  let Y : ι → K := fun i => y i.1.1 i.2.1 i.2.2
  have hP1 : ∀ i : ι, ∀ w ∈ S, w ≠ i.1.1 → w.valuation (Y i) ≤ w.valuation x := by
    intro i w hw hne
    have := hy i.1.1 i.2.1 i.2.2 w hw
    rw [if_neg hne, sub_zero] at this
    rw [hxv]; exact this
  have hP2 : ∀ i : ι, i.1.1.valuation (Y i - π i.1.1 ^ (i.2.1 : ℕ) * s i.1.1 i.2.2) ≤
      i.1.1.valuation x := by
    intro i
    have := hy i.1.1 i.2.1 i.2.2 i.1.1 i.1.2
    rw [if_pos rfl] at this
    rw [hxv]; exact this
  have hP3 : ∀ i : ι, ∀ w ∈ S, w.valuation (Y i) ≤ 1 := by
    intro i w hw
    by_cases hwi : w = i.1.1
    · subst hwi
      have h2 : Y i = (Y i - π i.1.1 ^ (i.2.1 : ℕ) * s i.1.1 i.2.2) +
          π i.1.1 ^ (i.2.1 : ℕ) * s i.1.1 i.2.2 := by ring
      rw [h2]
      refine Valuation.map_add_le _ ((hP2 i).trans (hx1 _ hw).le) ?_
      rw [map_mul, map_pow, hπv]
      exact mul_le_one' (pow_le_one' (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega) _)
        (hs1 _ _)
    · exact (hP1 i w hw hwi).trans (hx1 w hw).le
  have hli : LinearIndependent (IntermediateField.adjoin k {x}) Y := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    push Not at hne
    obtain ⟨i₀, hi₀⟩ := hne
    choose m c r t ht hc hgeq using fun i => exists_eq_zpow_mul_of_mem_adjoin hx (g i).2
    have hsum : ∑ i, (g i : K) * Y i = 0 := by simpa [Algebra.smul_def] using hg
    let T := Finset.univ.filter fun i => (g i : K) ≠ 0
    have hT : T.Nonempty := ⟨i₀, by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun h => hi₀ (Subtype.ext h)⟩
    obtain ⟨j, hjT, hjmin⟩ := T.exists_min_image m hT
    have hgj : (g j : K) ≠ 0 := by simpa [T] using hjT
    let d : ι → k := fun i => if (g i : K) ≠ 0 ∧ m i = m j then c i else 0
    have hA : ∀ w ∈ S, w.valuation (∑ i, algebraMap k K (d i) * Y i) ≤ w.valuation x := by
      intro w hw
      have heq : ∑ i, algebraMap k K (d i) * Y i =
          ∑ i, (algebraMap k K (d i) - x ^ (-m j) * g i) * Y i := by
        simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hsum, mul_zero,
          sub_zero]
      rw [heq]
      refine Valuation.map_sum_le _ fun i _ => ?_
      rw [map_mul]
      refine le_trans (mul_le_mul' ?_ (hP3 i w hw)) (le_of_eq (mul_one _))
      by_cases hgi : (g i : K) = 0
      · have hgi' : g i = 0 := Subtype.ext hgi
        have hdi : d i = 0 := by simp [d, hgi']
        rw [hdi, hgi, map_zero, mul_zero, sub_zero, map_zero]; exact zero_le
      · have hmij : m j ≤ m i := hjmin i (by
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; exact hgi)
        set W := algebraMap k K (c i) + x * (aeval x (r i) / aeval x (t i)) with hW
        have hW1 : w.valuation W ≤ 1 := by
          refine Valuation.map_add_le _ ?_ ((w.valuation_mul_aeval_div_le (hx1 w hw) _ (ht i)).trans
            (hx1 w hw).le)
          by_cases hci : c i = 0
          · rw [hci, map_zero, map_zero]; exact zero_le
          · rw [w.valuation_algebraMap' hci]
        rw [hgeq i]
        rcases hmij.lt_or_eq with hlt | heq'
        · have hdi : d i = 0 := by
            simp only [d, ne_eq, hgi, not_false_eq_true, true_and]
            rw [if_neg (by omega)]
          obtain ⟨n, hn⟩ : ∃ n : ℕ, m i - m j = n + 1 := ⟨(m i - m j - 1).toNat, by omega⟩
          have hpow : x ^ (-m j) * (x ^ m i * W) = x ^ (n + 1) * W := by
            rw [← mul_assoc, ← zpow_add₀ hx0, show -m j + m i = ((n + 1 : ℕ) : ℤ) by push_cast; omega,
              zpow_natCast]
          rw [hdi, map_zero, zero_sub, hpow, Valuation.map_neg, map_mul, map_pow, pow_succ]
          refine le_trans (mul_le_of_le_one_right' hW1) ?_
          exact mul_le_of_le_one_left' (pow_le_one' (hx1 w hw).le _)
        · have hdi : d i = c i := by
            simp only [d, ne_eq, hgi, not_false_eq_true, true_and]
            rw [if_pos heq'.symm]
          have hpow : x ^ (-m j) * (x ^ m i * W) = W := by
            rw [← mul_assoc, ← zpow_add₀ hx0, ← heq', neg_add_cancel, zpow_zero, one_mul]
          rw [hdi, hpow, hW, sub_add_cancel_left, Valuation.map_neg]
          exact w.valuation_mul_aeval_div_le (hx1 w hw) _ (ht i)
    obtain ⟨⟨v, hvS⟩, a₀, α₀⟩ := j
    have hcj : d ⟨⟨v, hvS⟩, a₀, α₀⟩ ≠ 0 := by
      simp only [d, ne_eq, hgj, not_false_eq_true, and_self, if_true]
      exact hc _ hgj
    let v₀ : S := ⟨v, hvS⟩
    let B : ι → K := fun i => if i.1 = v₀ then π i.1.1 ^ (i.2.1 : ℕ) * s i.1.1 i.2.2 else 0
    have hBsum : ∑ i, algebraMap k K (d i) * B i =
        ∑ a : Fin (v.ord x).toNat, ∑ α : Fin v.deg,
          algebraMap k K (d ⟨v₀, a, α⟩) * (π v ^ (a : ℕ) * s v α) := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single v₀]
      · rw [Fintype.sum_prod_type]
        simp [B, v₀]
      · intro b _ hb
        refine Finset.sum_eq_zero fun p _ => ?_
        simp [B, hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hrest : v.valuation (∑ i, algebraMap k K (d i) * (Y i - B i)) ≤ v.valuation x := by
      refine Valuation.map_sum_le _ fun i _ => ?_
      rw [map_mul]
      refine le_trans (mul_le_of_le_one_left' ?_) ?_
      · by_cases hdi : d i = 0
        · rw [hdi, map_zero, map_zero]; exact zero_le
        · rw [v.valuation_algebraMap' hdi]
      · obtain ⟨⟨w, hw⟩, a, α⟩ := i
        by_cases hwv : w = v
        · subst hwv
          have hB : B ⟨⟨w, hw⟩, a, α⟩ = π w ^ (a : ℕ) * s w α := if_pos rfl
          rw [hB]; exact hP2 ⟨⟨w, hw⟩, a, α⟩
        · have hB : B ⟨⟨w, hw⟩, a, α⟩ = 0 := if_neg (fun h => hwv (congrArg Subtype.val h))
          rw [hB, sub_zero]
          exact hP1 _ v hvS (fun h => hwv h.symm)
    have hmain : v.valuation (∑ a : Fin (v.ord x).toNat, ∑ α : Fin v.deg,
        algebraMap k K (d ⟨v₀, a, α⟩) * (π v ^ (a : ℕ) * s v α)) ≤
        v.valuation (π v) ^ (v.ord x).toNat := by
      have hpe : v.valuation (π v) ^ (v.ord x).toNat = v.valuation x := by
        rw [hπv, ← WithZero.exp_nsmul, hxv, nsmul_eq_mul, Int.toNat_of_nonneg (hS v hvS).le]
        congr 1; ring
      rw [hpe, ← hBsum]
      have h3 : ∑ i, algebraMap k K (d i) * B i =
          ∑ i, algebraMap k K (d i) * Y i - ∑ i, algebraMap k K (d i) * (Y i - B i) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [h3]
      exact le_trans (Valuation.map_sub _ _ _) (max_le (hA v hvS) hrest)
    have hzero := v.eq_zero_of_valuation_sum_le (hs1 v) (hs v) (hπ0 v)
      (by rw [hπv, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega) _ _ hmain
    exact hcj (congrFun (congrFun hzero a₀) α₀)
  have hcard := hli.fintype_card_le_finrank
  have hι : Fintype.card ι = ∑ v ∈ S, (v.ord x).toNat * v.deg := by
    simp only [ι, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
    exact Finset.sum_coe_sort S (fun v => (v.ord x).toNat * v.deg)
  rw [← hι]
  exact hcard
end GroundTheory.FunctionField.Place

-- Prove2me | solution 1 for CyclicForrelation.Even.collision_count_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:15:14.016056+00:00
-- url     : https://prove2.me/submissions/6b4446dd-9474-47b4-81d2-447372d97df4

import Definitions.hex_2c.hex_9e.Def_CyclicForrelation_Even_multiShift

open CyclicForrelation.Even

namespace CyclicForrelation.Even.Aux_ccb

theorem amgm {ι : Type} [Fintype ι] (m : ℕ) (hm : 1 ≤ m) (hcard : Fintype.card ι = m)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∏ i, a i ≤ ((∑ i, a i) / m) ^ m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hw := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (1 : ℝ) / m) a
    (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]; field_simp)
    (fun i _ => ha i)
  rw [Real.finsetProd_rpow _ _ (fun i _ => ha i)] at hw
  have hP : 0 ≤ ∏ i, a i := Finset.prod_nonneg (fun i _ => ha i)
  have hS : ∑ i, (1 : ℝ) / m * a i = (∑ i, a i) / m := by
    rw [← Finset.mul_sum]; ring
  rw [hS] at hw
  have h2 := pow_le_pow_left₀ (Real.rpow_nonneg hP _) hw m
  rw [← Real.rpow_natCast ((∏ i, a i) ^ ((1 : ℝ) / m)), ← Real.rpow_mul hP] at h2
  rw [show (1 : ℝ) / m * (m : ℝ) = 1 by field_simp, Real.rpow_one] at h2
  exact h2

end CyclicForrelation.Even.Aux_ccb

open CyclicForrelation.Even.Aux_ccb

theorem solution (n m : ℕ) (hm : 2 ≤ m) (q : ℕ)
    (L : List (Fin (2 * m) × Cube n)) (hL : L.length ≤ q) :
    (∑ t : Fin (m - 1) → Cube n,
      (((Finset.univ.filter (fun y : Cube n =>
        (⟨2 * m - 1, by omega⟩, y) ∈ L ∧
        ∀ j : Fin (m - 1), (⟨2 * j.val + 1, by have := j.isLt; omega⟩, y + t j) ∈ L)).card : ℕ) : ℝ)) ≤
      ((q : ℝ) / m) ^ m := by
  classical
  -- index map
  let idx : Option (Fin (m - 1)) → Fin (2 * m) := fun o =>
    match o with
    | none => ⟨2 * m - 1, by omega⟩
    | some j => ⟨2 * j.val + 1, by have := j.isLt; omega⟩
  have hidx : Function.Injective idx := by
    intro o o' h
    cases o with
    | none =>
      cases o' with
      | none => rfl
      | some j' =>
        have := congrArg Fin.val h; simp [idx] at this; have := j'.isLt; omega
    | some j =>
      cases o' with
      | none =>
        have := congrArg Fin.val h; simp [idx] at this; have := j.isLt; omega
      | some j' =>
        have := congrArg Fin.val h; simp [idx] at this
        rw [Fin.ext_iff.mpr this]
  let Q : Option (Fin (m - 1)) → Finset (Cube n) := fun o => Finset.univ.filter (fun x => (idx o, x) ∈ L)
  -- counting identity
  have hcount : ∀ y : Cube n,
      (Finset.univ.filter (fun t : Fin (m - 1) → Cube n =>
        ∀ j : Fin (m - 1), (idx (some j), y + t j) ∈ L)).card = ∏ j, (Q (some j)).card := by
    intro y
    have h1 : Finset.univ.filter (fun t : Fin (m - 1) → Cube n =>
        ∀ j : Fin (m - 1), (idx (some j), y + t j) ∈ L) =
        Fintype.piFinset (fun j => Finset.univ.filter (fun u : Cube n => (idx (some j), y + u) ∈ L)) := by
      ext t; simp [Fintype.mem_piFinset]
    rw [h1, Fintype.card_piFinset]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    refine Finset.card_nbij' (fun u => y + u) (fun x => x - y) ?_ ?_ ?_ ?_
    · intro u hu; simpa [Q] using hu
    · intro x hx; simpa [Q] using hx
    · intro u _; simp
    · intro x _; simp
  have hsum_eq : (∑ t : Fin (m - 1) → Cube n,
      (Finset.univ.filter (fun y : Cube n =>
        (⟨2 * m - 1, by omega⟩, y) ∈ L ∧
        ∀ j : Fin (m - 1), (⟨2 * j.val + 1, by have := j.isLt; omega⟩, y + t j) ∈ L)).card) =
      (Q none).card * ∏ j, (Q (some j)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have : ∀ y : Cube n, (∑ t : Fin (m - 1) → Cube n,
        if ((⟨2 * m - 1, by omega⟩ : Fin (2 * m)), y) ∈ L ∧
          ∀ j : Fin (m - 1), ((⟨2 * j.val + 1, by have := j.isLt; omega⟩ : Fin (2 * m)), y + t j) ∈ L
        then 1 else 0) =
        if (idx none, y) ∈ L then ∏ j, (Q (some j)).card else 0 := by
      intro y
      rw [← hcount y, Finset.card_filter]
      by_cases hy : (idx none, y) ∈ L
      · rw [if_pos hy]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        have hy' : ((⟨2 * m - 1, by omega⟩ : Fin (2 * m)), y) ∈ L := hy
        simp only [hy', true_and]
        rfl
      · rw [if_neg hy]
        refine Finset.sum_eq_zero (fun t _ => ?_)
        have hy' : ¬ ((⟨2 * m - 1, by omega⟩ : Fin (2 * m)), y) ∈ L := hy
        simp [hy']
    rw [Finset.sum_congr rfl (fun y _ => this y), ← Finset.sum_filter, Finset.sum_const,
      smul_eq_mul]
  -- sum of sizes
  have hsizes : ∑ o, (Q o).card ≤ q := by
    have h1 : ∑ o, (Q o).card =
        (Finset.univ.filter (fun p : Option (Fin (m - 1)) × Cube n => (idx p.1, p.2) ∈ L)).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun o _ => ?_)
      rw [Finset.card_filter]
    rw [h1]
    refine le_trans ?_ ((List.toFinset_card_le L).trans hL)
    refine Finset.card_le_card_of_injOn (fun p => (idx p.1, p.2)) ?_ ?_
    · intro p hp
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp
      simpa using hp
    · intro p _ p' _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (hidx h.1) h.2
  -- AM-GM
  have hprod : ((Q none).card : ℝ) * ∏ j, ((Q (some j)).card : ℝ) =
      ∏ o, ((Q o).card : ℝ) := by
    rw [Fintype.prod_option]
  have hcardO : Fintype.card (Option (Fin (m - 1))) = m := by
    rw [Fintype.card_option, Fintype.card_fin]; omega
  have hA := amgm m (by omega) hcardO (fun o => ((Q o).card : ℝ)) (fun _ => Nat.cast_nonneg _)
  have hS : (∑ o, ((Q o).card : ℝ)) ≤ q := by exact_mod_cast hsizes
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hle : (∑ o, ((Q o).card : ℝ)) / m ≤ (q : ℝ) / m := div_le_div_of_nonneg_right hS hm0.le
  have hfin := hA.trans (pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) hm0.le) hle m)
  rw [← Nat.cast_sum, hsum_eq]
  push_cast
  rw [hprod]
  exact hfin

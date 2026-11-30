-- Prove2me | solution 1 for GirthBethe.Sharp.gamma_deletion_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:42:30.393926+00:00
-- url     : https://prove2.me/submissions/57081e6b-21a2-4e36-85de-dcd8fa1432f8

import Mathlib
import Definitions.hex_52.hex_e2.Def_GirthBethe_Sharp_LocalFunctionals
import Theorems.hex_d2.hex_56.Thm_GirthBethe_Sharp_anariRezaei_subset_formula

open Finset GirthBethe.Sharp

namespace GBx_LOC

/-- weight `k! (n-1-k)! / n!` -/
noncomputable def wt (k n : ℕ) : ℝ :=
  ((k.factorial * (n - 1 - k).factorial : ℕ) / (n.factorial : ℕ) : ℝ)

lemma wt_step (k n : ℕ) (h : k + 1 ≤ n) : wt k (n + 1) + wt (k + 1) (n + 1) = wt k n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = k + 1 + m := ⟨n - (k + 1), by omega⟩
  unfold wt
  have e1 : k + 1 + m + 1 - 1 - k = m + 1 := by omega
  have e2 : k + 1 + m + 1 - 1 - (k + 1) = m := by omega
  have e3 : k + 1 + m - 1 - k = m := by omega
  rw [e1, e2, e3]
  have e4 : k + 1 + m + 1 = (k + 1 + m) + 1 := rfl
  rw [e4, Nat.factorial_succ (k + 1 + m), Nat.factorial_succ m, Nat.factorial_succ k]
  have hpos : (0 : ℝ) < ((k + 1 + m).factorial : ℕ) := by exact_mod_cast Nat.factorial_pos _
  push_cast
  field_simp
  ring

/-- subset-form sum over a finset `s` -/
noncomputable def W {κ : Type*} [DecidableEq κ] (s : Finset κ) (r : κ → ℝ) : ℝ :=
  ∑ i ∈ s, r i * ∑ T ∈ (s.erase i).powerset, wt T.card s.card * Real.log (r i + ∑ j ∈ T, r j)

lemma W_insert_zero {κ : Type*} [DecidableEq κ] (s : Finset κ) (r : κ → ℝ) (x : κ)
    (hx : x ∉ s) (hr : r x = 0) : W (insert x s) r = W s r := by
  unfold W
  rw [sum_insert hx, hr, zero_mul, zero_add, card_insert_of_notMem hx]
  refine sum_congr rfl fun i hi => ?_
  congr 1
  have hxi : x ≠ i := fun h => hx (h ▸ hi)
  rw [erase_insert_of_ne hxi, sum_powerset_insert (fun h => hx (mem_of_mem_erase h)), ← sum_add_distrib]
  refine sum_congr rfl fun T hT => ?_
  rw [mem_powerset] at hT
  have hxT : x ∉ T := fun h => hx (mem_of_mem_erase (hT h))
  rw [card_insert_of_notMem hxT, sum_insert hxT, hr, zero_add, ← add_mul,
    wt_step T.card s.card ?_]
  have := card_le_card hT
  rw [card_erase_of_mem hi] at this
  have := card_pos.mpr ⟨i, hi⟩
  omega

lemma W_union_zero {κ : Type*} [DecidableEq κ] (s : Finset κ) (r : κ → ℝ) (D : Finset κ) :
    Disjoint s D → (∀ x ∈ D, r x = 0) → W (s ∪ D) r = W s r := by
  induction D using Finset.induction_on with
  | empty => intro _ _; rw [union_empty]
  | insert x D hxD ih =>
    intro hdis hr
    rw [disjoint_insert_right] at hdis
    rw [union_insert, W_insert_zero _ _ _ ?_ (hr x (mem_insert_self _ _)),
      ih hdis.2 (fun y hy => hr y (mem_insert_of_mem hy))]
    rw [mem_union, not_or]; exact ⟨hdis.1, hxD⟩

lemma sum_powerset_map {α β : Type*} [DecidableEq β] (f : α ↪ β) (s : Finset α)
    (g : Finset β → ℝ) :
    ∑ U ∈ (s.map f).powerset, g U = ∑ T ∈ s.powerset, g (T.map f) := by
  have : (s.map f).powerset = s.powerset.map ⟨fun T => T.map f, map_injective f⟩ := by
    ext U
    simp only [mem_powerset, mem_map, Function.Embedding.coeFn_mk]
    rw [subset_map_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩
  rw [this, sum_map]
  rfl

lemma W_map {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (f : ι ↪ κ) (s : Finset ι)
    (q : κ → ℝ) : W (s.map f) q = W s (q ∘ f) := by
  unfold W
  rw [sum_map, card_map]
  refine sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply]
  congr 1
  rw [← map_erase, sum_powerset_map]
  refine sum_congr rfl fun T _ => ?_
  rw [card_map, sum_map]

lemma anari_eq_W {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) :
    anariRezaei q = W univ q + compEntropy q := by
  rw [anariRezaei_subset_formula]
  unfold W wt
  rw [card_univ]


lemma wt_rel (k d : ℕ) (h : k + 2 ≤ d) :
    (d : ℝ) * wt k d = ((d - 1 - k : ℕ) : ℝ) * wt k (d - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = k + 2 + m := ⟨d - (k + 2), by omega⟩
  unfold wt
  have e1 : k + 2 + m - 1 - k = m + 1 := by omega
  have e2 : k + 2 + m - 1 = k + 1 + m := by omega
  have e3 : k + 1 + m - 1 - k = m := by omega
  rw [e1, e2, e3]
  have e4 : k + 2 + m = (k + 1 + m) + 1 := by omega
  rw [e4, Nat.factorial_succ (k + 1 + m), Nat.factorial_succ m]
  have hpos : (0 : ℝ) < ((k + 1 + m).factorial : ℕ) := by exact_mod_cast Nat.factorial_pos _
  push_cast
  field_simp

lemma sum_wt_one {β : Type*} (u : Finset β) :
    ∑ T ∈ u.powerset, wt T.card (u.card + 1) = 1 := by
  rw [sum_powerset_apply_card (fun k => wt k (u.card + 1))]
  have : ∀ k ∈ range (u.card + 1), (u.card.choose k) • wt k (u.card + 1) =
      1 / ((u.card + 1 : ℕ) : ℝ) := by
    intro k hk
    rw [mem_range] at hk
    have hk' : k ≤ u.card := by omega
    unfold wt
    rw [nsmul_eq_mul]
    have e : u.card + 1 - 1 - k = u.card - k := by omega
    rw [e, Nat.factorial_succ]
    have key := Nat.choose_mul_factorial_mul_factorial hk'
    have hpos : (0 : ℝ) < (u.card.factorial : ℕ) := by exact_mod_cast Nat.factorial_pos _
    have key' : ((u.card.choose k : ℕ) : ℝ) * (k.factorial : ℕ) * ((u.card - k).factorial : ℕ) =
        (u.card.factorial : ℕ) := by exact_mod_cast key
    push_cast at key' ⊢
    field_simp
    linear_combination key'
  rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul]
  field_simp

lemma powerset_erase_eq {β : Type*} [DecidableEq β] (s : Finset β) (a : β) :
    (s.erase a).powerset = s.powerset.filter (fun T => a ∉ T) := by
  ext T
  simp only [mem_powerset, mem_filter]
  constructor
  · intro h; exact ⟨h.trans (erase_subset _ _), fun ha => by simpa using h ha⟩
  · rintro ⟨h1, h2⟩ x hx
    rw [mem_erase]; exact ⟨fun hxa => h2 (hxa ▸ hx), h1 hx⟩

lemma double_count {β : Type*} [DecidableEq β] (s : Finset β) (g : Finset β → ℝ) :
    ∑ a ∈ s, ∑ T ∈ (s.erase a).powerset, g T =
      ∑ T ∈ s.powerset, ((s.card - T.card : ℕ) : ℝ) * g T := by
  simp_rw [powerset_erase_eq, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun T hT => ?_
  rw [mem_powerset] at hT
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← card_sdiff_of_subset hT]
  congr 3
  ext x; simp [mem_sdiff]

/-- `c * negMulLog (x / c) = negMulLog x + x * log c` for `c > 0` -/
lemma nml_div (x c : ℝ) (hc : 0 < c) :
    c * Real.negMulLog (x / c) = Real.negMulLog x + x * Real.log c := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  unfold Real.negMulLog
  rw [Real.log_div hx hc.ne']
  field_simp
  ring

lemma W_point {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (a : ι) (ha : p a = 1)
    (h0 : ∀ j, j ≠ a → p j = 0) :
    shannon p = 0 ∧ compEntropy p = 0 ∧ W univ p = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold shannon FuchsThesis.Types.entropy
    refine sum_eq_zero fun j _ => ?_
    by_cases hj : j = a
    · rw [hj, ha]; simp
    · rw [h0 j hj]; simp
  · unfold compEntropy
    refine sum_eq_zero fun j _ => ?_
    by_cases hj : j = a
    · rw [hj, ha]; simp
    · rw [h0 j hj]; simp
  · unfold W
    refine sum_eq_zero fun j _ => ?_
    by_cases hj : j = a
    · subst hj
      rw [ha, one_mul]
      refine sum_eq_zero fun T hT => ?_
      rw [mem_powerset] at hT
      have : ∑ x ∈ T, p x = 0 := sum_eq_zero fun x hx => h0 x (by simpa using hT hx)
      rw [this]; simp
    · rw [h0 j hj, zero_mul]

lemma gamma_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) :
    gammaFun p = shannon p + 2 * W univ p := by
  unfold gammaFun; rw [anari_eq_W]; ring

end GBx_LOC

open GBx_LOC in
theorem solution (d : ℕ) (q : Fin d → ℝ) (hq : q ∈ stdSimplex ℝ (Fin d)) :
    (d : ℝ) * gammaFun q = localBethe q + ∑ a, weightedDeletion q a := by
  obtain ⟨hnn, hsum⟩ := hq
  by_cases hpt : ∃ a, q a = 1
  · -- point mass
    obtain ⟨a, ha⟩ := hpt
    have h0 : ∀ j, j ≠ a → q j = 0 := by
      intro j hj
      have h1 := add_sum_erase univ q (mem_univ a)
      rw [hsum, ha] at h1
      have h2 : ∑ x ∈ univ.erase a, q x = 0 := by linarith
      exact (sum_eq_zero_iff_of_nonneg (fun x _ => hnn x)).mp h2 j (by simp [hj])
    obtain ⟨hH, hC, hW⟩ := W_point q a ha h0
    have hG : gammaFun q = 0 := by rw [gamma_eq, hH, hW]; ring
    rw [hG, mul_zero]
    unfold localBethe
    rw [hH, hC, sub_zero, zero_add]
    symm
    refine sum_eq_zero fun b _ => ?_
    unfold weightedDeletion
    by_cases hb : b = a
    · subst hb; simp [ha]
    · rw [if_neg (by rw [h0 b hb]; norm_num)]
      have hdel : ∀ j : {i // i ≠ b}, deletion q b j = q j := by
        intro j; unfold deletion; rw [h0 b hb]; simp
      obtain ⟨hH', -, hW'⟩ := W_point (deletion q b) ⟨a, Ne.symm hb⟩
        (by rw [hdel]; exact ha) (fun j hj => by
          rw [hdel]; exact h0 j (fun h => hj (Subtype.ext h)))
      rw [gamma_eq, hH', hW']; ring
  push Not at hpt
  have hlt : ∀ a, q a < 1 := by
    intro a
    have := single_le_sum (fun x _ => hnn x) (mem_univ a)
    rw [hsum] at this
    exact lt_of_le_of_ne this (hpt a)
  have hc : ∀ a, 0 < 1 - q a := fun a => by linarith [hlt a]
  have hd2 : 2 ≤ d := by
    by_contra hd
    interval_cases d
    · simp at hsum
    · have := hlt 0
      rw [Fin.sum_univ_one] at hsum; linarith
  have hsum_erase : ∀ a, ∑ x ∈ univ.erase a, q x = 1 - q a := by
    intro a; have := add_sum_erase univ q (mem_univ a); rw [hsum] at this; linarith
  have hcard_erase : ∀ a : Fin d, (univ.erase a).card = d - 1 := by
    intro a; rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  -- shannon of deletion
  have hDH : ∀ a, (1 - q a) * shannon (deletion q a) =
      shannon q - Real.negMulLog (q a) + (1 - q a) * Real.log (1 - q a) := by
    intro a
    unfold shannon FuchsThesis.Types.entropy deletion
    rw [← sum_subtype (univ.erase a) (p := fun i => i ≠ a) (by simp)
      (fun i => Real.negMulLog (q i / (1 - q a))), mul_sum]
    simp_rw [nml_div _ _ (hc a)]
    rw [sum_add_distrib, ← sum_mul, hsum_erase a]
    have := add_sum_erase univ (fun i => Real.negMulLog (q i)) (mem_univ a)
    linarith
  -- the A-terms
  set A : Fin d → ℝ := fun a => ∑ i ∈ univ.erase a, q i *
    ∑ T ∈ ((univ.erase a).erase i).powerset, wt T.card (d - 1) * Real.log (q i + ∑ j ∈ T, q j)
    with hA
  have hDW : ∀ a, (1 - q a) * W univ (deletion q a) = A a - (1 - q a) * Real.log (1 - q a) := by
    intro a
    have hmap : (univ : Finset {i : Fin d // i ≠ a}).map (Function.Embedding.subtype _) =
        univ.erase a := by
      ext x; simp
    have hcomp : deletion q a = (fun j => q j / (1 - q a)) ∘ Function.Embedding.subtype _ := rfl
    rw [hcomp, ← W_map, hmap]
    unfold W
    rw [hcard_erase a, mul_sum, hA]
    have hterm : ∀ i ∈ univ.erase a, (1 - q a) * (q i / (1 - q a) *
        ∑ T ∈ ((univ.erase a).erase i).powerset,
          wt T.card (d - 1) * Real.log (q i / (1 - q a) + ∑ j ∈ T, q j / (1 - q a))) =
        q i * ∑ T ∈ ((univ.erase a).erase i).powerset,
          wt T.card (d - 1) * Real.log (q i + ∑ j ∈ T, q j) - q i * Real.log (1 - q a) := by
      intro i hi
      have hone : ∑ T ∈ ((univ.erase a).erase i).powerset, wt T.card (d - 1) = 1 := by
        have := sum_wt_one ((univ.erase a).erase i)
        rwa [card_erase_of_mem hi, hcard_erase a, show d - 1 - 1 + 1 = d - 1 by omega] at this
      have hca := hc a
      rw [← mul_assoc, mul_div_cancel₀ _ hca.ne', mul_sum, mul_sum]
      rw [show q i * Real.log (1 - q a) = q i * Real.log (1 - q a) *
          ∑ T ∈ ((univ.erase a).erase i).powerset, wt T.card (d - 1) by rw [hone, mul_one],
        mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun T _ => ?_
      rw [← sum_div, ← add_div]
      rcases (add_nonneg (hnn i) (sum_nonneg (s := T) fun j _ => hnn j)).eq_or_lt with h | h
      · have hqi : q i = 0 := by
          have := hnn i
          have := sum_nonneg (s := T) fun j _ => hnn j
          linarith
        rw [hqi]; simp
      · rw [Real.log_div h.ne' hca.ne']; ring
    rw [sum_congr rfl hterm, sum_sub_distrib, ← sum_mul, hsum_erase a]
  -- sum of the A-terms
  have hsumA : ∑ a, A a = (d : ℝ) * W univ q := by
    have hswap : ∀ F : Fin d → Fin d → ℝ,
        ∑ a, ∑ i ∈ univ.erase a, F a i = ∑ i, ∑ a ∈ univ.erase i, F a i :=
      fun F => sum_comm' (fun a i => by simp [ne_comm])
    simp only [hA]
    refine (hswap _).trans ?_
    unfold W
    rw [card_univ, Fintype.card_fin, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum]
    simp_rw [erase_right_comm (s := univ) (a := _) (b := i)]
    rw [double_count, hcard_erase i]
    simp only [mul_sum]
    refine sum_congr rfl fun T hT => ?_
    rw [mem_powerset] at hT
    have hk : T.card ≤ d - 1 := hcard_erase i ▸ card_le_card hT
    have key : (d : ℝ) * (wt T.card d * Real.log (q i + ∑ j ∈ T, q j)) =
        ((d - 1 - T.card : ℕ) : ℝ) * (wt T.card (d - 1) * Real.log (q i + ∑ j ∈ T, q j)) := by
      rcases (show T.card + 2 ≤ d ∨ T.card = d - 1 by omega) with h | h
      · rw [← mul_assoc, wt_rel _ _ h, mul_assoc]
      · have hTe : T = univ.erase i := eq_of_subset_of_card_le hT (by rw [hcard_erase i, h])
        have hone : q i + ∑ j ∈ T, q j = 1 := by
          rw [hTe]; have := add_sum_erase univ q (mem_univ i); rw [hsum] at this; exact this
        rw [hone, Real.log_one]; ring
    first
      | linear_combination q i * key
      | linear_combination (-(q i)) * key
  have hWD : ∀ a, weightedDeletion q a = shannon q - Real.negMulLog (q a) -
      (1 - q a) * Real.log (1 - q a) + 2 * A a := by
    intro a
    unfold weightedDeletion
    rw [if_neg (hpt a), gamma_eq, mul_add, hDH, mul_left_comm, hDW]
    ring
  rw [sum_congr rfl (fun a _ => hWD a)]
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum]
  rw [hsumA, gamma_eq]
  have hHs : shannon q = ∑ a, Real.negMulLog (q a) := rfl
  have hCs : compEntropy q = -∑ a, (1 - q a) * Real.log (1 - q a) := by
    unfold compEntropy; rw [sum_neg_distrib]
  unfold localBethe
  rw [hCs, ← hHs]
  ring

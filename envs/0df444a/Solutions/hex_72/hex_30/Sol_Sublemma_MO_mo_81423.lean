-- Prove2me | solution 1 for Sublemma.MO.mo_81423
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T03:07:31.759619+00:00
-- url     : https://prove2.me/submissions/bc50b43c-c68f-4849-a229-107dd52190cb

import Mathlib
import Definitions.hex_da.hex_e2.Def_Sublemma_Rem_mo_81423

set_option autoImplicit false

open Problem
open Filter Topology

open scoped BigOperators

namespace OMA.P_mo_81423

open Problem

/-- Inserting the final arrival at rank `r` preserves the order of the first `k` arrivals. -/
private def addLast {k : ℕ} (p : Arrival k) (r : Fin (k + 1)) : Arrival (k + 1) :=
  (finSuccEquiv' (Fin.last k)).trans (p.optionCongr.trans (finSuccEquiv' r).symm)

@[simp] private lemma addLast_last {k : ℕ} (p : Arrival k) (r : Fin (k + 1)) :
    addLast p r (Fin.last k) = r := by
  simp [addLast]

@[simp] private lemma addLast_castSucc {k : ℕ} (p : Arrival k) (r : Fin (k + 1)) (i : Fin k) :
    addLast p r i.castSucc = r.succAbove (p i) := by
  simp [addLast, finSuccEquiv'_last_apply_castSucc]

private def eraseLast {k : ℕ} (p : Arrival (k + 1)) : Arrival k :=
  ((finSuccAboveEquiv (Fin.last k)).trans
    (p.subtypeEquiv fun i => by simp)).trans (finSuccAboveEquiv (p (Fin.last k))).symm

@[simp] private lemma eraseLast_apply {k : ℕ} (p : Arrival (k + 1)) (i : Fin k) :
    (p (Fin.last k)).succAbove (eraseLast p i) = p i.castSucc := by
  change ((finSuccAboveEquiv (p (Fin.last k))) (eraseLast p i)).val = _
  unfold eraseLast
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  simp [finSuccAboveEquiv_apply]

private def lastEquiv (k : ℕ) : Arrival k × Fin (k + 1) ≃ Arrival (k + 1) where
  toFun x := addLast x.1 x.2
  invFun p := (eraseLast p, p (Fin.last k))
  left_inv := by
    rintro ⟨p, r⟩
    refine Prod.ext ?_ (addLast_last _ _)
    apply Equiv.ext
    intro i
    apply (Fin.succAbove_right_injective (p := r))
    have h := eraseLast_apply (addLast p r) i
    simpa using h
  right_inv := by
    intro p
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp

private noncomputable def avg (k : ℕ) (f : Arrival k → ℝ) : ℝ :=
  (∑ p, f p) / (k.factorial : ℝ)

private lemma avg_mono {k : ℕ} {f g : Arrival k → ℝ} (h : ∀ p, f p ≤ g p) :
    avg k f ≤ avg k g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => h p) (by positivity)

/-- Given the preceding relative order, the final relative rank is uniform. -/
private lemma avg_succ (k : ℕ) (f : Arrival (k + 1) → ℝ) :
    avg (k + 1) f = avg k (fun p => (∑ r, f (addLast p r)) / (k + 1 : ℝ)) := by
  have h : (∑ p, f p) = ∑ x : Arrival k × Fin (k + 1), f (addLast x.1 x.2) :=
    Fintype.sum_equiv (lastEquiv k).symm _ _ fun p => by
      exact congrArg f ((lastEquiv k).apply_symm_apply p).symm
  unfold avg
  rw [h, Fintype.sum_prod_type, ← Finset.sum_div, Nat.factorial_succ]
  push_cast
  simp only [div_div]

private lemma successProb_eq_avg {n : ℕ} (m : ℕ) (goal : Finset (Fin n) → Prop)
    [DecidablePred goal] (s : Rule n) :
    (successProb m goal s : ℝ) =
      avg n (fun p => if goal (chosenRanks m s p) then 1 else 0) := by
  unfold successProb avg
  push_cast
  congr 1
  rw [Finset.sum_boole]


private def restrict {k : ℕ} (s : Rule (k + 1)) : Rule k :=
  fun p i => s (addLast p (Fin.last k)) i.castSucc

private lemma sameUpTo_addLast {k : ℕ} {p q : Arrival k} {i : Fin k}
    (h : SameUpTo p q i) (r t : Fin (k + 1)) :
    SameUpTo (addLast p r) (addLast q t) i.castSucc := by
  intro a b ha hb
  have ha' : a ≠ Fin.last k := fun he => (not_le_of_gt (Fin.castSucc_lt_last i)) (he ▸ ha)
  have hb' : b ≠ Fin.last k := fun he => (not_le_of_gt (Fin.castSucc_lt_last i)) (he ▸ hb)
  obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.mpr ha'
  obtain ⟨b, rfl⟩ := Fin.exists_castSucc_eq.mpr hb'
  simpa only [addLast_castSucc, Fin.succAbove_lt_succAbove_iff] using h a b (by simpa using ha)
    (by simpa using hb)

private lemma adapted_restrict {k : ℕ} {s : Rule (k + 1)} (hs : Adapted s) :
    Adapted (restrict s) := by
  intro p q i h
  exact hs _ _ _ (sameUpTo_addLast h _ _)

private lemma restrict_apply {k : ℕ} {s : Rule (k + 1)} (hs : Adapted s)
    (p : Arrival k) (r : Fin (k + 1)) (i : Fin k) :
    s (addLast p r) i.castSucc = restrict s p i :=
  hs _ _ _ (sameUpTo_addLast (fun _ _ _ _ => Iff.rfl) _ _)

private def accepts {k : ℕ} (s : Rule k) (p : Arrival k) : List (Fin k) :=
  (List.finRange k).filter (s p)

private def first {k : ℕ} (s : Rule k) (p : Arrival k) : Option (Fin k) :=
  (accepts s p).head?

private lemma accepts_addLast {k : ℕ} {s : Rule (k + 1)} (hs : Adapted s)
    (p : Arrival k) (r : Fin (k + 1)) :
    accepts s (addLast p r) = (accepts (restrict s) p).map Fin.castSucc ++
      (if s (addLast p r) (Fin.last k) then [Fin.last k] else []) := by
  simp only [accepts, List.finRange_succ_last, List.filter_append, List.filter_map,
    Function.comp_def, restrict_apply hs p r, List.filter_cons, List.filter_nil]

private lemma first_addLast {k : ℕ} {s : Rule (k + 1)} (hs : Adapted s)
    (p : Arrival k) (r : Fin (k + 1)) :
    first s (addLast p r) =
      match first (restrict s) p with
      | some i => some i.castSucc
      | none => if s (addLast p r) (Fin.last k) then some (Fin.last k) else none := by
  unfold first
  rw [accepts_addLast hs]
  cases accepts (restrict s) p <;> cases s (addLast p r) (Fin.last k) <;> rfl

private def recordRule (c k : ℕ) : Rule k := fun p i =>
  decide (c ≤ i.val ∧
    ((∀ j : Fin k, j < i → p i < p j) ∨ (∀ j : Fin k, j < i → p j < p i)))

private lemma recordRule_adapted (c k : ℕ) : Adapted (recordRule c k) := by
  intro p q i h
  apply Bool.eq_iff_iff.mpr
  simp only [recordRule, decide_eq_true_eq]
  simp only [and_congr_right_iff]
  intro _
  exact or_congr
    (forall_congr' fun j => imp_congr_right fun hj => h i j le_rfl hj.le)
    (forall_congr' fun j => imp_congr_right fun hj => h j i hj.le le_rfl)

private lemma restrict_recordRule (c k : ℕ) :
    restrict (recordRule c (k + 1)) = recordRule c k := by
  funext p i
  unfold restrict recordRule
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  have h (j : Fin (k + 1)) (hj : j < i.castSucc) :
      j ≠ Fin.last k := fun h =>
        (not_lt_of_ge (Fin.le_last _)) (h ▸ hj)
  have hl : (∀ j : Fin (k + 1), j < i.castSucc →
      addLast p (Fin.last k) i.castSucc < addLast p (Fin.last k) j) ↔
      (∀ j : Fin k, j < i → p i < p j) := by
    constructor
    · intro h j hj
      simpa using h j.castSucc (by simpa using hj)
    · intro hp j hj
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr (h j hj)
      simpa using hp j (by simpa using hj)
  have hr : (∀ j : Fin (k + 1), j < i.castSucc →
      addLast p (Fin.last k) j < addLast p (Fin.last k) i.castSucc) ↔
      (∀ j : Fin k, j < i → p j < p i) := by
    constructor
    · intro h j hj
      simpa using h j.castSucc (by simpa using hj)
    · intro hp j hj
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr (h j hj)
      simpa using hp j (by simpa using hj)
  rw [hl, hr]
  rfl

private lemma recordRule_addLast (c k : ℕ) (p : Arrival k) (r : Fin (k + 1)) :
    recordRule c (k + 1) (addLast p r) (Fin.last k) = true ↔
      c ≤ k ∧ (r = 0 ∨ r = Fin.last k) := by
  simp only [recordRule, decide_eq_true_eq, Fin.val_last, addLast_last]
  apply and_congr_right
  intro _
  apply or_congr
  · constructor
    · intro h
      by_contra hn
      obtain ⟨i, hi⟩ := (addLast p r).surjective 0
      have hh : i ≠ Fin.last k := by
        intro he
        exact hn (by simpa [he] using hi)
      have := h i (Fin.lt_last_iff_ne_last.mpr hh)
      rw [hi] at this
      exact (not_lt_of_ge (Fin.zero_le r)) this
    · rintro rfl j hj
      apply Fin.pos_iff_ne_zero.mpr
      intro he
      apply hj.ne
      exact (addLast p 0).injective (by simpa using he)
  · constructor
    · intro h
      by_contra hn
      obtain ⟨i, hi⟩ := (addLast p r).surjective (Fin.last k)
      have hh : i ≠ Fin.last k := by
        intro he
        exact hn (by simpa [he] using hi)
      have := h i (Fin.lt_last_iff_ne_last.mpr hh)
      rw [hi] at this
      exact (not_lt_of_ge (Fin.le_last r)) this
    · rintro rfl j hj
      apply Fin.lt_last_iff_ne_last.mpr
      intro he
      apply hj.ne
      exact (addLast p (Fin.last k)).injective (by simpa using he)


/-- Each surviving extreme contributes the fraction `k / N` to the conditional payoff. -/
private noncomputable def bwPicked (N k : ℕ) (i : Fin k) : ℝ :=
  (k : ℝ) / N * ((if i.val = 0 then 1 else 0) + (if i.val + 1 = k then 1 else 0))

/-- The continuation value is constant up to the cutoff and quadratic thereafter. -/
private noncomputable def bwFree (N k : ℕ) : ℝ :=
  let j := max (N / 2) k
  2 * (j : ℝ) * ((N : ℝ) - j) / ((N : ℝ) * (N - 1))

private noncomputable def bwPotential (N k : ℕ) (s : Rule k) (p : Arrival k) : ℝ :=
  match first s p with
  | some i => bwPicked N k (p i)
  | none => bwFree N k

private lemma sum_rank_min {k : ℕ} (i : Fin k) :
    (∑ r : Fin (k + 1), if (r.succAbove i).val = 0 then (1 : ℝ) else 0) =
      if i.val = 0 then (k : ℝ) else 0 := by
  have : NeZero k := ⟨by have := i.isLt; omega⟩
  have hi {r : Fin (k + 1)} :
      (r.succAbove i).val = 0 ↔ r ≠ 0 ∧ i.val = 0 := by
    by_cases hr : r = 0
    · simp [hr]
    · rw [Fin.val_eq_zero_iff, Fin.succAbove_eq_zero_iff hr, ← Fin.val_eq_zero_iff]
      simp [hr]
  simp only [hi]
  split_ifs with h
  · rw [Fin.sum_univ_succ]
    simp [h]
  · simp [h]

private lemma sum_rank_max {k : ℕ} (i : Fin k) :
    (∑ r : Fin (k + 1), if (r.succAbove i).val + 1 = k + 1 then (1 : ℝ) else 0) =
      if i.val + 1 = k then (k : ℝ) else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by have := i.isLt; omega)
  have he (r : Fin (k + 2)) : r.val + 1 = k + 2 ↔ r = Fin.last (k + 1) := by
    rw [Fin.ext_iff, Fin.val_last]
    omega
  have he' : i.val + 1 = k + 1 ↔ i = Fin.last k := by
    rw [Fin.ext_iff, Fin.val_last]
    omega
  simp only [he, he']
  have hi {r : Fin (k + 2)} : r.succAbove i = Fin.last (k + 1) ↔
      r ≠ Fin.last (k + 1) ∧ i = Fin.last k := by
    by_cases hr : r = Fin.last (k + 1)
    · simp [hr, Fin.ne_of_lt (Fin.castSucc_lt_last i)]
    · simp [hr, Fin.succAbove_eq_last_iff hr]
  simp only [hi]
  by_cases h : i = Fin.last k
  · rw [Fin.sum_univ_castSucc]
    simp [h, Fin.ne_of_lt (Fin.castSucc_lt_last _)]
  · simp [h]

private lemma bwPicked_avg (N : ℕ) {k : ℕ} (i : Fin k) :
    (∑ r : Fin (k + 1), bwPicked N (k + 1) (r.succAbove i)) / (k + 1 : ℝ) =
      bwPicked N k i := by
  unfold bwPicked
  rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_rank_min, sum_rank_max]
  push_cast
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  have hscale (q : Prop) [Decidable q] :
      (if q then (k : ℝ) else 0) = (k : ℝ) * (if q then 1 else 0) := by split <;> simp
  rw [hscale, hscale, ← mul_add]
  rw [div_mul_eq_mul_div, div_div, mul_comm (N : ℝ), ← div_div]
  rw [div_mul_eq_mul_div]
  by_cases hN : N = 0
  · simp [hN]
  · have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    field_simp

private lemma bwFree_ge_zero {N k : ℕ} (hk : k ≤ N) : 0 ≤ bwFree N k := by
  unfold bwFree
  have hj : max (N / 2) k ≤ N := max_le (Nat.div_le_self _ _) hk
  have hN : ((max (N / 2) k : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr hj
  have hN' : (0 : ℝ) ≤ (N : ℝ) - 1 ∨ N = 0 := by
    by_cases h : 1 ≤ N
    · exact Or.inl (sub_nonneg.mpr (by exact_mod_cast h))
    · exact Or.inr (by omega)
  rcases hN' with h | rfl
  · exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hN))
      (mul_nonneg (by positivity) h)
  · simp

private lemma bwFree_before {N k : ℕ} (h : k < N / 2) :
    bwFree N (k + 1) = bwFree N k := by
  simp [bwFree, max_eq_left h.le, max_eq_left (show k + 1 ≤ N / 2 by omega)]

private lemma before_record {N k : ℕ} (hN : 2 ≤ N) (hk : k < N / 2) (r : Fin (k + 1)) :
    bwPicked N (k + 1) r ≤ bwFree N (k + 1) := by
  have hn : (0 : ℝ) < N := by positivity
  have hn1 : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < N by omega))
  have hc : (N / 2 : ℕ) ≤ N := Nat.div_le_self _ _
  have hkc : ((k : ℝ) + 1) ≤ (N / 2 : ℕ) := by exact_mod_cast (show k + 1 ≤ N / 2 by omega)
  have hhalf : (2 : ℝ) * (N / 2 : ℕ) ≤ N := by exact_mod_cast (show 2 * (N / 2) ≤ N by omega)
  have hc2 : (2 : ℝ) ≤ 2 * (N / 2 : ℕ) := by exact_mod_cast (show 2 ≤ 2 * (N / 2) by omega)
  unfold bwFree bwPicked
  rw [max_eq_left (show k + 1 ≤ N / 2 by omega)]
  have he : (k : ℝ) + 1 ≤ 2 * (N / 2 : ℕ) * ((N : ℝ) - (N / 2 : ℕ)) / ((N : ℝ) - 1) := by
    apply (le_div_iff₀ hn1).mpr
    calc
      ((k : ℝ) + 1) * ((N : ℝ) - 1) ≤ (N / 2 : ℕ) * ((N : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right hkc hn1.le
      _ ≤ 2 * (N / 2 : ℕ) * ((N : ℝ) - (N / 2 : ℕ)) := by
        have h0 : (0 : ℝ) ≤ (N / 2 : ℕ) := by positivity
        have hh : (N : ℝ) - 1 ≤ 2 * ((N : ℝ) - (N / 2 : ℕ)) := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hh h0]
  have htwo : (2 : ℝ) ≤ 2 * (N / 2 : ℕ) * ((N : ℝ) - (N / 2 : ℕ)) / ((N : ℝ) - 1) := by
    apply (le_div_iff₀ hn1).mpr
    have h' : (N : ℝ) - 1 ≤ (N / 2 : ℕ) * ((N : ℝ) - (N / 2 : ℕ)) := by
      have h0 : (0 : ℝ) ≤ (N / 2 : ℕ) - 1 := by linarith
      have h1 : (0 : ℝ) ≤ (N : ℝ) - (N / 2 : ℕ) - 1 := by linarith
      nlinarith [mul_nonneg h0 h1]
    linarith
  rw [mul_comm (N : ℝ), ← div_div]
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hn.le
  push_cast
  have hr := r.isLt
  split_ifs with h0 hlast hlast
  · have hk0 : k = 0 := by omega
    norm_num [hk0] at ⊢
    exact htwo
  · simpa using he
  · simpa using he
  · simpa using (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity).trans he

private lemma after_record {N k : ℕ} (hN : 2 ≤ N) (hk : N / 2 ≤ k) :
    bwFree N (k + 1) ≤ (k + 1 : ℝ) / N := by
  have hn : (0 : ℝ) < N := by positivity
  have hn1 : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < N by omega))
  have hi : (N : ℝ) ≤ 2 * ((k : ℝ) + 1) - 1 := by
    have hh : (N : ℝ) + 1 ≤ 2 * ((k : ℝ) + 1) := by
      exact_mod_cast (show N + 1 ≤ 2 * (k + 1) by omega)
    linarith
  unfold bwFree
  rw [max_eq_right (by omega : N / 2 ≤ k + 1), mul_comm (N : ℝ), ← div_div]
  push_cast
  apply div_le_div_of_nonneg_right _ hn.le
  apply (div_le_iff₀ hn1).mpr
  calc
    _ = ((k : ℝ) + 1) * (2 * ((N : ℝ) - ((k : ℝ) + 1))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private lemma bwFree_after_mean {N k : ℕ} (hN : 2 ≤ N) (hk : N / 2 ≤ k) :
    ((2 : ℝ) * ((k + 1 : ℝ) / N) + ((k : ℝ) - 1) * bwFree N (k + 1)) /
      (k + 1 : ℝ) = bwFree N k := by
  have hn : (N : ℝ) ≠ 0 := by positivity
  have hn1 : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < N by omega))
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  unfold bwFree
  rw [max_eq_right (by omega : N / 2 ≤ k + 1), max_eq_right hk]
  push_cast
  field_simp
  ring


private noncomputable def bwChoice (N k : ℕ) (r : Fin (k + 1)) : ℝ :=
  if N / 2 ≤ k ∧ (r = 0 ∨ r = Fin.last k) then bwPicked N (k + 1) r else bwFree N (k + 1)

private lemma bwChoice_mean {N k : ℕ} (hN : 2 ≤ N) :
    (∑ r, bwChoice N k r) / (k + 1 : ℝ) = bwFree N k := by
  by_cases hk : N / 2 ≤ k
  · have hk' : 1 ≤ k := by omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have hi (i : Fin k) : i.castSucc.succ ≠ Fin.last (k + 1) := by
      rw [← Fin.succ_last]
      exact fun h => (Fin.castSucc_lt_last i).ne (Fin.succ_injective _ h)
    have hleft : bwChoice N (k + 1) 0 = (k + 1 + 1 : ℝ) / N := by
      simp [bwChoice, hk, bwPicked, Nat.cast_succ]
    have hright : bwChoice N (k + 1) (Fin.last (k + 1)) = (k + 1 + 1 : ℝ) / N := by
      simp [bwChoice, hk, bwPicked, Nat.cast_succ]
    have hmid (i : Fin k) : bwChoice N (k + 1) i.castSucc.succ = bwFree N (k + 1 + 1) := by
      simp [bwChoice, hi]
    rw [hleft, Fin.succ_last, hright]
    simp_rw [hmid]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]
    have hh := bwFree_after_mean hN hk
    simp only [Nat.cast_succ] at hh
    convert hh using 1; ring
  · have hpos : (k : ℝ) + 1 ≠ 0 := by positivity
    simp [bwChoice, hk, bwFree_before (Nat.lt_of_not_ge hk), nsmul_eq_mul, hpos]

private lemma bwChoice_ge {N k : ℕ} (hN : 2 ≤ N) (hk : k < N)
    (r : Fin (k + 1)) (b : Bool) :
    (if b then bwPicked N (k + 1) r else bwFree N (k + 1)) ≤ bwChoice N k r := by
  by_cases hc : N / 2 ≤ k
  · by_cases hr : r = 0 ∨ r = Fin.last k
    · have hk' : 1 ≤ k := by omega
      have he : bwPicked N (k + 1) r = (k + 1 : ℝ) / N := by
        rcases hr with rfl | rfl <;> simp [bwPicked, show k ≠ 0 by omega]
      cases b
      · simpa [bwChoice, hc, hr, he] using after_record hN hc
      · simp [bwChoice, hc, hr]
    · have hr0 : r.val ≠ 0 := fun h => hr (Or.inl (Fin.ext h))
      have hr1 : r.val ≠ k := by
        intro h
        apply hr ∘ Or.inr
        exact Fin.ext h
      cases b
      · simp [bwChoice, hc, hr]
      · simpa [bwChoice, hc, hr, bwPicked, hr0, hr1] using
          bwFree_ge_zero (N := N) (k := k + 1) (by omega)
  · cases b
    · simp [bwChoice, hc]
    · simpa [bwChoice, hc] using before_record hN (Nat.lt_of_not_ge hc) r

private lemma bw_step_le {N k : ℕ} (hN : 2 ≤ N) (hk : k < N) (s : Rule (k + 1))
    (hs : Adapted s) (p : Arrival k) :
    (∑ r, bwPotential N (k + 1) s (addLast p r)) / (k + 1 : ℝ) ≤
      bwPotential N k (restrict s) p := by
  cases h : first (restrict s) p with
  | none =>
    rw [bwPotential, h, ← bwChoice_mean hN (k := k)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro r _
    have hb := bwChoice_ge hN hk r (s (addLast p r) (Fin.last k))
    cases he : s (addLast p r) (Fin.last k) <;>
      simpa [bwPotential, first_addLast hs, h, he] using hb
  | some i =>
    simp only [bwPotential, first_addLast hs, h, addLast_castSucc, bwPicked_avg, le_refl]

private lemma bw_step_eq {N k : ℕ} (hN : 2 ≤ N) (p : Arrival k) :
    (∑ r, bwPotential N (k + 1) (recordRule (N / 2) (k + 1)) (addLast p r)) /
      (k + 1 : ℝ) = bwPotential N k (recordRule (N / 2) k) p := by
  cases h : first (recordRule (N / 2) k) p with
  | none =>
    rw [bwPotential, h, ← bwChoice_mean hN (k := k)]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    simp only [bwPotential, first_addLast (recordRule_adapted _ _), restrict_recordRule, h,
      recordRule_addLast, bwChoice]
    by_cases hr : N / 2 ≤ k ∧ (r = 0 ∨ r = Fin.last k) <;> simp [hr]
  | some i =>
    simp only [bwPotential, first_addLast (recordRule_adapted _ _), restrict_recordRule, h,
      addLast_castSucc, bwPicked_avg]


private lemma first_zero (s : Rule 0) (p : Arrival 0) : first s p = none := rfl

private lemma verify_bw {N k : ℕ} (hN : 2 ≤ N) (hk : k ≤ N) (s : Rule k)
    (hs : Adapted s) : avg k (bwPotential N k s) ≤ bwFree N 0 := by
  induction k with
  | zero => simp [avg, bwPotential, first_zero]
  | succ k ih =>
    rw [avg_succ]
    exact (avg_mono (bw_step_le hN (by omega) s hs)).trans
      (ih (by omega) _ (adapted_restrict hs))

private lemma verify_bw_rule {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    avg k (bwPotential N k (recordRule (N / 2) k)) = bwFree N 0 := by
  induction k with
  | zero => simp [avg, bwPotential, first_zero]
  | succ k ih => simpa only [avg_succ, bw_step_eq hN] using ih

private lemma bwFree_self (N : ℕ) : bwFree N N = 0 := by
  simp [bwFree, max_eq_right (Nat.div_le_self _ _)]

private lemma bw_terminal {N : ℕ} (hN : 2 ≤ N) (s : Rule N) (p : Arrival N) :
    bwPotential N N s p = if BestOrWorst N (chosenRanks 1 s p) then 1 else 0 := by
  have hn : (N : ℝ) ≠ 0 := by positivity
  unfold bwPotential first chosenRanks
  change _ = if BestOrWorst N ((((accepts s p).take 1).map p).toFinset) then 1 else 0
  cases h : accepts s p with
  | nil => simp [bwFree_self]
  | cons i l =>
    simp only [List.head?_cons, List.take_succ_cons, List.take_zero, List.map_cons,
      List.map_nil, List.toFinset_cons, List.toFinset_nil, Finset.insert_empty]
    have he : BestOrWorst N ({p i} : Finset (Fin N)) ↔ (p i).val = 0 ∨ (p i).val + 1 = N := by
      change (∃ r, ({p i} : Finset (Fin N)) = {r} ∧ _) ↔ _
      simp
    simp only [he]
    unfold bwPicked
    rw [div_self hn, one_mul]
    by_cases h0 : (p i).val = 0 <;> by_cases h1 : (p i).val + 1 = N <;>
      simp_all
    omega

private lemma opt_eq_of_max {n m : ℕ} {goal : Finset (Fin n) → Prop} [DecidablePred goal]
    {s : Rule n} (hs : Adapted s) (hmax : ∀ t, Adapted t → successProb m goal t ≤ successProb m goal s) :
    optValue m goal = (successProb m goal s : ℝ) := by
  unfold optValue
  refine le_antisymm (csSup_le ⟨_, s, hs, rfl⟩ ?_) (le_csSup ?_ ⟨s, hs, rfl⟩)
  · rintro _ ⟨t, ht, rfl⟩
    exact Rat.cast_le.mpr (hmax t ht)
  · refine ⟨(successProb m goal s : ℝ), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact Rat.cast_le.mpr (hmax t ht)

private lemma bw_halfRule {N : ℕ} (hN : 2 ≤ N) :
    optValue 1 (BestOrWorst N) = bwFree N 0 ∧
      (successProb 1 (BestOrWorst N) (halfRule N) : ℝ) = bwFree N 0 := by
  have hs : Adapted (halfRule N) := recordRule_adapted _ _
  have hev : (successProb 1 (BestOrWorst N) (halfRule N) : ℝ) = bwFree N 0 := by
    rw [successProb_eq_avg]
    change avg N (fun p => if BestOrWorst N (chosenRanks 1 (recordRule (N / 2) N) p)
      then 1 else 0) = _
    rw [← verify_bw_rule hN N]
    congr 1
    funext p
    exact (bw_terminal hN _ _).symm
  refine ⟨?_, hev⟩
  rw [← hev]
  apply opt_eq_of_max hs
  intro t ht
  have h := verify_bw hN le_rfl t ht
  rw [← hev] at h
  have hh : bwPotential N N t =
      (fun p => if BestOrWorst N (chosenRanks 1 t p) then 1 else 0) :=
    funext (bw_terminal hN t)
  rw [hh, ← successProb_eq_avg] at h
  exact_mod_cast h

private lemma bw_one :
    optValue 1 (BestOrWorst 1) = 1 ∧
      (successProb 1 (BestOrWorst 1) (halfRule 1) : ℝ) = 1 := by
  have he : (successProb 1 (BestOrWorst 1) (halfRule 1) : ℝ) = 1 := by
    rw [successProb_eq_avg]
    have hp (p : Arrival 1) : BestOrWorst 1 (chosenRanks 1 (halfRule 1) p) := by
      have hh : halfRule 1 p 0 = true := by
        simp [halfRule, show ∀ j : Fin 1, ¬j < 0 by simp]
      refine ⟨p 0, ?_, Or.inl (by exact Fin.val_eq_zero_iff.mpr (Subsingleton.elim _ _))⟩
      simp [chosenRanks, List.finRange_succ, hh]
    simp [hp, avg]
  refine ⟨?_, he⟩
  rw [← he]
  apply opt_eq_of_max (recordRule_adapted _ _)
  intro t _
  have h : (successProb 1 (BestOrWorst 1) t : ℝ) ≤ 1 := by
    rw [successProb_eq_avg]
    have h := avg_mono (k := 1) (g := fun _ => 1)
      (f := fun p => if BestOrWorst 1 (chosenRanks 1 t p) then 1 else 0)
      (fun p => by split <;> norm_num)
    simpa [avg, Fintype.card_perm] using h
  rw [← he] at h
  exact_mod_cast h

theorem bestOrWorst :
    (∀ m : ℕ,
      optValue 1 (BestOrWorst (2 * m + 1)) = ((m : ℝ) + 1) / (2 * (m : ℝ) + 1) ∧
      optValue 1 (BestOrWorst (2 * m + 2)) = ((m : ℝ) + 1) / (2 * (m : ℝ) + 1)) ∧
    (∀ n : ℕ, 1 ≤ n →
      Adapted (halfRule n) ∧
      (successProb 1 (BestOrWorst n) (halfRule n) : ℝ) = optValue 1 (BestOrWorst n)) := by
  constructor
  · intro m
    constructor
    · by_cases hm : m = 0
      · subst m
        norm_num at ⊢
        exact bw_one.1
      · rw [(bw_halfRule (N := 2 * m + 1) (by omega)).1]
        unfold bwFree
        rw [max_eq_left (Nat.zero_le _), show (2 * m + 1) / 2 = m by omega]
        have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
        push_cast
        field_simp
        ring
    · rw [(bw_halfRule (N := 2 * m + 2) (by omega)).1]
      unfold bwFree
      rw [max_eq_left (Nat.zero_le _), show (2 * m + 2) / 2 = m + 1 by omega]
      push_cast
      have h : (0 : ℝ) < 2 * (m : ℝ) + 2 - 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      rw [show 2 * (m : ℝ) + 2 - 1 = 2 * (m : ℝ) + 1 by ring]
      have h' : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
      have h'' : (0 : ℝ) < 2 * (m : ℝ) + 2 := by positivity
      field_simp
      ring
  · intro n hn
    refine ⟨recordRule_adapted _ _, ?_⟩
    by_cases h : n = 1
    · rw [h, bw_one.1, bw_one.2]
    · have h := bw_halfRule (N := n) (by omega)
      exact h.2.trans h.1.symm


open Filter Topology

private lemma sum_succAbove {k : ℕ} (i : Fin k) (f : ℕ → ℝ) :
    (∑ r : Fin (k + 1), f (r.succAbove i).val) =
      (i.val + 1 : ℝ) * f (i.val + 1) + ((k - i.val : ℕ) : ℝ) * f i.val := by
  classical
  have he (r : Fin (k + 1)) :
      f (r.succAbove i).val =
        if r ≤ i.castSucc then f (i.val + 1) else f i.val := by
    split_ifs with h
    · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.val_succ]
    · rw [Fin.succAbove_of_castSucc_lt _ _ (lt_of_not_ge h), Fin.val_castSucc]
  simp_rw [he]
  rw [Finset.sum_ite]
  have hl : (Finset.univ.filter fun r : Fin (k + 1) => r ≤ i.castSucc) = Finset.Iic i.castSucc := by
    ext r
    simp
  have hr : (Finset.univ.filter fun r : Fin (k + 1) => ¬r ≤ i.castSucc) = Finset.Ioi i.castSucc := by
    ext r
    simp
  rw [hl, hr]
  simp [Fin.card_Iic, Fin.card_Ioi, nsmul_eq_mul]

/-- A candidate of relative rank `i` needs exactly `m - i` lower insertions to reach rank `m`. -/
private noncomputable def medPicked (m : ℕ) (q : ℝ) (j i : ℕ) : ℝ :=
  if i ≤ m then q ^ j * (j.choose (m - i) : ℝ) else 0

private lemma medPicked_nonneg (m j i : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ medPicked m q j i := by
  unfold medPicked
  split <;> positivity

private lemma medPicked_out {m j i : ℕ} {q : ℝ} (h : i + j < m) :
    medPicked m q j i = 0 := by
  simp [medPicked, show j < m - i by omega, Nat.choose_eq_zero_of_lt]

private lemma medPicked_pascal (m j i : ℕ) (q : ℝ) :
    medPicked m q (j + 1) i = q * (medPicked m q j i + medPicked m q j (i + 1)) := by
  by_cases hi : i < m
  · rw [medPicked, if_pos hi.le, medPicked, if_pos (by omega : i ≤ m),
      medPicked, if_pos (by omega : i + 1 ≤ m),
      show m - i = (m - (i + 1)) + 1 by omega, Nat.choose_succ_succ']
    push_cast
    ring
  · obtain rfl | hi' := (le_of_not_gt hi).eq_or_lt
    · simp [medPicked]
      ring
    · simp [medPicked, not_le.mpr hi', show ¬i + 1 ≤ m by omega]

private lemma medPicked_step {m k K : ℕ} (hk : k < 2 * m + 1)
    (hcut : 2 * m + 1 - K ≤ k) (hK : K < 2 * m + 1) (i : Fin k) :
    let N := 2 * m + 1
    let j := N - (k + 1)
    let q := (m : ℝ) / ((N - K : ℕ) : ℝ)
    (∑ r : Fin (k + 1), medPicked m q j (r.succAbove i).val) / (k + 1 : ℝ) ≤
      medPicked m q (N - k) i.val := by
  dsimp only
  let j := 2 * m + 1 - (k + 1)
  let q := (m : ℝ) / (((2 * m + 1 - K : ℕ) : ℝ))
  have hq : 0 ≤ q := by dsimp [q]; positivity
  change _ ≤ medPicked m q _ _
  rw [sum_succAbove (f := medPicked m q j), show 2 * m + 1 - k = j + 1 by dsimp [j]; omega,
    medPicked_pascal]
  have ha : (i.val + 1 : ℝ) * medPicked m q j (i.val + 1) ≤
      m * medPicked m q j (i.val + 1) := by
    by_cases h : i.val + 1 ≤ m
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (medPicked_nonneg _ _ _ hq)
    · simp [medPicked, h]
  have hb : ((k - i.val : ℕ) : ℝ) * medPicked m q j i.val ≤
      m * medPicked m q j i.val := by
    by_cases h : k - i.val ≤ m
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (medPicked_nonneg _ _ _ hq)
    · have h' : i.val + j < m := by dsimp [j]; omega
      simp only [medPicked_out h', mul_zero, le_refl]
  have hdiv : (m : ℝ) / ((k : ℝ) + 1) ≤ q := by
    dsimp [q]
    apply div_le_div_of_nonneg_left (by positivity)
    · exact Nat.cast_pos.mpr (by omega)
    · have hh : (((2 * m + 1 - K : ℕ) : ℝ)) ≤ k := Nat.cast_le.mpr hcut
      linarith
  calc
    _ ≤ (m * medPicked m q j (i.val + 1) + m * medPicked m q j i.val) / (k + 1 : ℝ) :=
      div_le_div_of_nonneg_right (add_le_add ha hb) (by positivity)
    _ = ((m : ℝ) / ((k : ℝ) + 1)) * (medPicked m q j i.val + medPicked m q j (i.val + 1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hdiv
      (add_nonneg (medPicked_nonneg _ _ _ hq) (medPicked_nonneg _ _ _ hq))

private noncomputable def medRate (m K : ℕ) : ℝ := (m : ℝ) / ((2 * m + 1 - K : ℕ) : ℝ)

private noncomputable def medCost (m K : ℕ) : ℝ := ((K + 1 : ℕ) : ℝ) * 2 ^ K /
  ((2 * m + 1 - K : ℕ) : ℝ)

private lemma medRate_nonneg (m K : ℕ) : 0 ≤ medRate m K := by
  unfold medRate
  positivity

private lemma medCost_nonneg (m K : ℕ) : 0 ≤ medCost m K := by
  unfold medCost
  positivity

private lemma medPicked_sum_bound {m k K j : ℕ} (hm : K ≤ m) (hj : j ≤ K) :
    (∑ r : Fin (k + 1), medPicked m (medRate m K) j r.val) ≤ ((K + 1 : ℕ) : ℝ) * 2 ^ K := by
  classical
  have hq : medRate m K ≤ 1 := by
    unfold medRate
    apply (div_le_one (by exact Nat.cast_pos.mpr (by omega))).mpr
    exact Nat.cast_le.mpr (by omega)
  have he (r : Fin (k + 1)) :
      medPicked m (medRate m K) j r.val ≤
        if r.val ≤ m ∧ m ≤ r.val + j then (2 : ℝ) ^ K else 0 := by
    by_cases h : r.val ≤ m ∧ m ≤ r.val + j
    · rw [if_pos h, medPicked, if_pos h.1]
      calc
        _ ≤ (1 : ℝ) ^ j * (j.choose (m - r.val) : ℝ) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (medRate_nonneg _ _) hq _) (by positivity)
        _ ≤ _ := by
          rw [one_pow, one_mul]
          have hc : (j.choose (m - r.val) : ℝ) ≤ (2 : ℝ) ^ j := by
            exact_mod_cast Nat.choose_le_two_pow j (m - r.val)
          exact hc.trans (pow_le_pow_right₀ (by norm_num) hj)
    · rw [if_neg h]
      by_cases hr : r.val ≤ m
      · exact le_of_eq (medPicked_out (by omega))
      · simp [medPicked, hr]
  refine (Finset.sum_le_sum fun r _ => he r).trans ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hc : (Finset.univ.filter fun r : Fin (k + 1) => r.val ≤ m ∧ m ≤ r.val + j).card ≤ K + 1 := by
    rw [← Finset.card_range (K + 1)]
    apply Finset.card_le_card_of_injOn (fun r : Fin (k + 1) => m - r.val)
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact Finset.mem_range.mpr (show m - r.val < K + 1 by omega)
    · intro r hr t ht hrt
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr ht
      change m - r.val = m - t.val at hrt
      exact Fin.ext (by omega)
  exact Nat.cast_le.mpr hc

private noncomputable def medRaw (m K k : ℕ) (s : Rule k) (p : Arrival k) : ℝ :=
  match first s p with
  | none => ((2 * m + 1 - k : ℕ) : ℝ) * medCost m K
  | some i => medPicked m (medRate m K) (2 * m + 1 - k) (p i).val

private lemma medRaw_step {m K k : ℕ} (hm : K ≤ m) (hk : k < 2 * m + 1)
    (hcut : 2 * m + 1 - K ≤ k) (s : Rule (k + 1)) (hs : Adapted s) (p : Arrival k) :
    (∑ r, medRaw m K (k + 1) s (addLast p r)) / (k + 1 : ℝ) ≤ medRaw m K k (restrict s) p := by
  cases h : first (restrict s) p with
  | some i =>
    simp only [medRaw, first_addLast hs, h, addLast_castSucc]
    exact medPicked_step hk hcut (by omega) (p i)
  | none =>
    let j := 2 * m + 1 - (k + 1)
    let q := medRate m K
    let D := medCost m K
    have H (r : Fin (k + 1)) :
        medRaw m K (k + 1) s (addLast p r) ≤ medPicked m q j r.val + (j : ℝ) * D := by
      cases hb : s (addLast p r) (Fin.last k)
      · simpa [medRaw, first_addLast hs, h, hb, j, q, D] using
          (le_add_of_nonneg_left (medPicked_nonneg m j r.val (medRate_nonneg m K)) :
            (j : ℝ) * D ≤ _)
      · simpa [medRaw, first_addLast hs, h, hb, j, q, D] using
          (le_add_of_nonneg_right (show 0 ≤ (j : ℝ) * D from
            mul_nonneg (by positivity) (medCost_nonneg m K)) : medPicked m q j r.val ≤ _)
    have hd : (k : ℝ) + 1 ≠ 0 := by positivity
    simp only [medRaw, h]
    rw [show 2 * m + 1 - k = j + 1 by dsimp [j]; omega, Nat.cast_succ]
    calc
      _ ≤ (∑ r : Fin (k + 1), (medPicked m q j r.val + (j : ℝ) * D)) / (k + 1 : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ => H r) (by positivity)
      _ = (∑ r : Fin (k + 1), medPicked m q j r.val) / (k + 1 : ℝ) + (j : ℝ) * D := by
        rw [Finset.sum_add_distrib, add_div]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]
        field_simp
      _ ≤ _ := by
        rw [add_mul, one_mul, add_comm ((j : ℝ) * D)]
        apply add_le_add_left
        exact (div_le_div_of_nonneg_right (medPicked_sum_bound hm (show j ≤ K by dsimp [j]; omega))
          (by positivity)).trans (div_le_div_of_nonneg_left (by positivity)
          (Nat.cast_pos.mpr (by omega)) (by
            have hh : (((2 * m + 1 - K : ℕ) : ℝ)) ≤ k := Nat.cast_le.mpr hcut
            linarith))


private noncomputable def medBound (m d : ℕ) : ℝ :=
  (medRate m (2 * d)) ^ (2 * d) * (d.centralBinom : ℝ) + (2 * d : ℕ) * medCost m (2 * d)

/-- Before the last `2 * d` arrivals, one bound covers both an early selection and a late selection. -/
private noncomputable def medPotential (m d k : ℕ) (s : Rule k) (p : Arrival k) : ℝ :=
  if k < 2 * m + 1 - 2 * d then medBound m d else medRaw m (2 * d) k s p

private lemma medPotential_step {m d k : ℕ} (hm : 2 * d ≤ m) (hk : k < 2 * m + 1)
    (s : Rule (k + 1)) (hs : Adapted s) (p : Arrival k) :
    (∑ r, medPotential m d (k + 1) s (addLast p r)) / (k + 1 : ℝ) ≤
      medPotential m d k (restrict s) p := by
  by_cases hc : k < 2 * m + 1 - 2 * d
  · rw [medPotential, if_pos hc]
    have he (r : Fin (k + 1)) : medPotential m d (k + 1) s (addLast p r) ≤ medBound m d := by
      unfold medPotential
      split_ifs with h
      · rfl
      · have hj : 2 * m + 1 - (k + 1) = 2 * d := by omega
        unfold medRaw medBound
        rw [hj]
        cases first s (addLast p r) with
        | none =>
          exact le_add_of_nonneg_left (mul_nonneg (pow_nonneg (medRate_nonneg _ _) _) (by positivity))
        | some i =>
          apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) (medCost_nonneg _ _))
          dsimp only
          unfold medPicked
          split_ifs
          · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.choose_le_centralBinom _ _))
              (pow_nonneg (medRate_nonneg _ _) _)
          · exact mul_nonneg (pow_nonneg (medRate_nonneg _ _) _) (by positivity)
    have hpos : (k : ℝ) + 1 ≠ 0 := by positivity
    calc
      _ ≤ (∑ _ : Fin (k + 1), medBound m d) / (k + 1 : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ => he r) (by positivity)
      _ = _ := by simp [nsmul_eq_mul, hpos]
  · simpa only [medPotential, if_neg hc, if_neg (show ¬k + 1 < 2 * m + 1 - 2 * d by omega)] using
      medRaw_step hm hk (by omega) s hs p

private lemma medPotential_terminal {m d : ℕ} (s : Rule (2 * m + 1)) (p : Arrival (2 * m + 1)) :
    medPotential m d (2 * m + 1) s p =
      if Median (2 * m + 1) (chosenRanks 1 s p) then 1 else 0 := by
  simp only [medPotential, not_lt_of_ge (Nat.sub_le _ _), if_false, medRaw, Nat.sub_self]
  unfold chosenRanks first
  change _ = if Median (2 * m + 1) ((((accepts s p).take 1).map p).toFinset) then 1 else 0
  cases h : accepts s p with
  | nil => simp
  | cons i l =>
    simp only [List.head?_cons, List.take_succ_cons, List.take_zero, List.map_cons,
      List.map_nil, List.toFinset_cons, List.toFinset_nil, Finset.insert_empty]
    have he : Median (2 * m + 1) ({p i} : Finset (Fin (2 * m + 1))) ↔ (p i).val = m := by
      change (∃ r, ({p i} : Finset (Fin (2 * m + 1))) = {r} ∧ _) ↔ _
      simp
    simp only [he]
    by_cases hi : (p i).val = m
    · simp [medPicked, hi]
    · by_cases hj : (p i).val ≤ m
      · have hd : 0 < m - (p i).val := by omega
        simp [medPicked, hi, hj, Nat.choose_eq_zero_of_lt hd]
      · simp [medPicked, hi, hj]

private lemma opt_le {n m : ℕ} {goal : Finset (Fin n) → Prop} [DecidablePred goal]
    {v : ℝ} (h : ∀ s, Adapted s → (successProb m goal s : ℝ) ≤ v) : optValue m goal ≤ v := by
  let s₀ : Rule n := fun _ _ => false
  have he : Adapted s₀ := fun _ _ _ _ => rfl
  apply csSup_le (s := (fun s : Rule n => (successProb m goal s : ℝ)) '' {s | Adapted s})
    ⟨(successProb m goal s₀ : ℝ), s₀, he, rfl⟩
  rintro _ ⟨s, hs, rfl⟩
  exact h s hs

private lemma opt_bddAbove {n m : ℕ} {goal : Finset (Fin n) → Prop} [DecidablePred goal] :
    BddAbove ((fun s : Rule n => (successProb m goal s : ℝ)) '' {s | Adapted s}) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨s, _, rfl⟩
  change (successProb m goal s : ℝ) ≤ 1
  rw [successProb_eq_avg]
  have h := avg_mono (k := n) (g := fun _ => 1)
    (f := fun p => if goal (chosenRanks m s p) then 1 else 0)
    (fun p => by split <;> norm_num)
  simpa [avg, Fintype.card_perm, Nat.factorial_ne_zero] using h

private lemma opt_ge_rule {n m : ℕ} {goal : Finset (Fin n) → Prop} [DecidablePred goal]
    {s : Rule n} (hs : Adapted s) : (successProb m goal s : ℝ) ≤ optValue m goal :=
  le_csSup opt_bddAbove ⟨s, hs, rfl⟩

private lemma opt_nonneg {n m : ℕ} {goal : Finset (Fin n) → Prop} [DecidablePred goal] :
    0 ≤ optValue m goal := by
  let s : Rule n := fun _ _ => false
  have hs : Adapted s := fun _ _ _ _ => rfl
  exact (show 0 ≤ (successProb m goal s : ℝ) by unfold successProb; positivity).trans (opt_ge_rule hs)

private lemma med_opt_bound {m d : ℕ} (hm : 2 * d ≤ m) :
    optValue 1 (Median (2 * m + 1)) ≤ medBound m d := by
  have hverify (k : ℕ) (hk : k ≤ 2 * m + 1) (s : Rule k) (hs : Adapted s) :
      avg k (medPotential m d k s) ≤ medBound m d := by
    induction k with
    | zero =>
      have h : 0 < 2 * m + 1 - 2 * d := by omega
      simp [avg, medPotential, h]
    | succ k ih =>
      rw [avg_succ]
      exact (avg_mono (medPotential_step hm (by omega) s hs)).trans
        (ih (by omega) _ (adapted_restrict hs))
  apply opt_le
  intro s hs
  rw [successProb_eq_avg]
  exact (avg_mono fun p => (medPotential_terminal s p).ge).trans (hverify _ le_rfl _ hs)

private noncomputable def centralProb (d : ℕ) : ℝ := ((1 / 2 : ℝ) ^ (2 * d)) * d.centralBinom

private lemma centralProb_small (ε : ℝ) (hε : 0 < ε) : ∃ d : ℕ, centralProb d < ε := by
  have hr (d : ℕ) : centralProb (d + 1) = (2 * (d : ℝ) + 1) / (2 * (d + 1 : ℝ)) * centralProb d := by
    unfold centralProb
    have hh : ((d : ℝ) + 1) * ((d + 1).centralBinom : ℝ) =
        2 * (2 * (d : ℝ) + 1) * (d.centralBinom : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ d
    rw [show 2 * (d + 1) = 2 * d + 2 by omega, pow_add]
    have hd : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    linear_combination hh
  have hbound (d : ℕ) : ((d : ℝ) + 1) * (centralProb d)^2 ≤ 1 := by
    induction d with
    | zero => norm_num [centralProb]
    | succ d ih =>
      rw [Nat.cast_succ, hr]
      have hrat : ((d : ℝ) + 1 + 1) * ((2 * (d : ℝ) + 1) / (2 * ((d : ℝ) + 1)))^2 ≤
          (d : ℝ) + 1 := by
        rw [div_pow, ← mul_div_assoc]
        apply (div_le_iff₀ (by positivity)).mpr
        have h : (0 : ℝ) ≤ d := by positivity
        nlinarith
      rw [mul_pow, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hrat (sq_nonneg _)).trans ih
  obtain ⟨d, hd⟩ := exists_nat_gt (1 / ε^2)
  refine ⟨d, lt_of_not_ge fun h => ?_⟩
  have hd' : (1 : ℝ) < ((d : ℝ) + 1) * ε^2 := by
    have hh := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hd
    nlinarith
  exact (not_lt_of_ge (hbound d)) (hd'.trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le h 2) (by positivity)))

private lemma medBound_tendsto (d : ℕ) :
    Tendsto (fun m => medBound m d) atTop (𝓝 (centralProb d)) := by
  let K := 2 * d
  have h_atTop : Tendsto (fun m : ℕ => (((2 * m + 1 - K : ℕ) : ℝ))) atTop atTop := by
    refine tendsto_atTop.mpr ?_
    intro z
    obtain ⟨c, hc⟩ := exists_nat_gt z
    filter_upwards [eventually_ge_atTop (c + K)] with m hm
    exact hc.le.trans (Nat.cast_le.mpr (by omega))
  have h_cost : Tendsto (fun m => medCost m K) atTop (𝓝 0) := by
    simpa [medCost, div_eq_mul_inv] using
      (tendsto_const_nhds (x := ((K + 1 : ℕ) : ℝ) * (2 : ℝ) ^ K)).mul
        (tendsto_inv_atTop_zero.comp h_atTop)
  have he : (fun m => medRate m K) =ᶠ[atTop]
      (fun m : ℕ => (1 : ℝ) / (2 + (1 - (K : ℝ)) * (m : ℝ)⁻¹)) := by
    filter_upwards [eventually_ge_atTop (K + 1)] with m hm
    have h0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : (0 : ℝ) < 2 * (m : ℝ) + 1 - (K : ℝ) := by
      apply sub_pos.mpr
      exact_mod_cast (show K < 2 * m + 1 by omega)
    unfold medRate
    rw [Nat.cast_sub (by omega)]
    push_cast
    have h2 : (2 : ℝ) + (1 - (K : ℝ)) * (m : ℝ)⁻¹ ≠ 0 := by
      intro h
      have hh := congrArg (· * (m : ℝ)) h
      field_simp at hh
      linarith
    field_simp
    ring
  have h_rate : Tendsto (fun m => medRate m K) atTop (𝓝 (1 / 2 : ℝ)) := by
    apply Tendsto.congr' he.symm
    have hh : Tendsto (fun m : ℕ => 2 + (1 - (K : ℝ)) * (m : ℝ)⁻¹) atTop (𝓝 (2 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ) - (K : ℝ))).mul tendsto_inv_atTop_nhds_zero_nat)
    simpa using hh.inv₀ (by norm_num)
  simpa [medBound, centralProb, K] using
    ((h_rate.pow K).mul (tendsto_const_nhds (x := (d.centralBinom : ℝ)))).add
      ((tendsto_const_nhds (x := (K : ℝ))).mul h_cost)

theorem median_limit :
    Tendsto (fun m : ℕ => optValue 1 (Median (2 * m + 1))) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d, hd⟩ := centralProb_small ε hε
  have he := (medBound_tendsto d).eventually (gt_mem_nhds hd)
  filter_upwards [he, eventually_ge_atTop (2 * d)] with m hm hm'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg opt_nonneg]
  exact (med_opt_bound hm').trans_lt hm


private def low {k : ℕ} (a : Fin k) : Prop := a.val = 0

private def high {k : ℕ} (a : Fin k) : Prop := a.val + 1 = k

private instance {k : ℕ} (a : Fin k) : Decidable (low a) := inferInstanceAs (Decidable (a.val = 0))

private instance {k : ℕ} (a : Fin k) : Decidable (high a) :=
  inferInstanceAs (Decidable (a.val + 1 = k))

private def edge {k : ℕ} (a : Fin k) : Prop := low a ∨ high a

private instance {k : ℕ} (a : Fin k) : Decidable (edge a) :=
  inferInstanceAs (Decidable (low a ∨ high a))

private def opposite {k : ℕ} (a b : Fin k) : Prop := (low a ∧ high b) ∨ (high a ∧ low b)

private instance {k : ℕ} (a b : Fin k) : Decidable (opposite a b) :=
  inferInstanceAs (Decidable ((low a ∧ high b) ∨ (high a ∧ low b)))

private lemma low_iff {k : ℕ} (a : Fin (k + 1)) : low a ↔ a = 0 := Fin.val_eq_zero_iff

private lemma high_iff {k : ℕ} (a : Fin (k + 1)) : high a ↔ a = Fin.last k := by
  rw [high, Fin.ext_iff, Fin.val_last]
  omega

private lemma not_high_of_low {k : ℕ} (hk : 2 ≤ k) {a : Fin k} (h : low a) : ¬high a := by
  unfold low high at *
  omega

private lemma low_succAbove {k : ℕ} (r : Fin (k + 2)) (a : Fin (k + 1)) :
    low (r.succAbove a) ↔ ¬low r ∧ low a := by
  simp only [low_iff]
  by_cases h : r = 0
  · simp [h]
  · simp [h, Fin.succAbove_eq_zero_iff h]

private lemma high_succAbove {k : ℕ} (r : Fin (k + 2)) (a : Fin (k + 1)) :
    high (r.succAbove a) ↔ ¬high r ∧ high a := by
  simp only [high_iff]
  by_cases h : r = Fin.last (k + 1)
  · simp [h, Fin.ne_of_lt (Fin.castSucc_lt_last a)]
  · simp [h, Fin.succAbove_eq_last_iff h]

private lemma sum_edges {k : ℕ} (hk : 1 ≤ k) (f : Fin (k + 1) → ℝ) (x : ℝ)
    (h : ∀ i, ¬edge i → f i = x) :
    (∑ i, f i) = f 0 + f (Fin.last k) + ((k : ℝ) - 1) * x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.succ_last]
  have hi (i : Fin k) : f i.castSucc.succ = x := by
    apply h
    simp only [edge, low_iff, high_iff, not_or, Fin.succ_ne_zero, not_false_eq_true, true_and, ← Fin.succ_last]
    exact fun h => (Fin.castSucc_lt_last i).ne (Fin.succ_injective _ h)
  simp_rw [hi]
  simp [nsmul_eq_mul, Nat.cast_succ, add_assoc, add_comm]

private def pickedRanks {k : ℕ} (s : Rule k) (p : Arrival k) : List (Fin k) :=
  (accepts s p).map p

private lemma pickedRanks_addLast {k : ℕ} {s : Rule (k + 1)} (hs : Adapted s)
    (p : Arrival k) (r : Fin (k + 1)) :
    pickedRanks s (addLast p r) = (pickedRanks (restrict s) p).map r.succAbove ++
      (if s (addLast p r) (Fin.last k) then [r] else []) := by
  unfold pickedRanks
  rw [accepts_addLast hs, List.map_append]
  congr 1
  · simp [List.map_map, Function.comp_def]
  · split <;> simp

private def acceptTwo {k : ℕ} (r : Fin (k + 1)) (l : List (Fin k)) : Bool :=
  match l with
  | [] => decide (edge r)
  | [a] => decide ((low a ∧ high r) ∨ (high a ∧ low r))
  | _ :: _ :: _ => false

private def twoRule (c : ℕ) : (k : ℕ) → Rule k
  | 0 => fun _ i => i.elim0
  | k + 1 => fun p i => Fin.lastCases
      (if c ≤ k then acceptTwo (p (Fin.last k)) (pickedRanks (twoRule c k) (eraseLast p)) else false)
      (fun j => twoRule c k (eraseLast p) j) i

@[simp] private lemma eraseLast_addLast {k : ℕ} (p : Arrival k) (r : Fin (k + 1)) :
    eraseLast (addLast p r) = p := congrArg Prod.fst ((lastEquiv k).symm_apply_apply (p, r))

@[simp] private lemma addLast_eraseLast {k : ℕ} (p : Arrival (k + 1)) :
    addLast (eraseLast p) (p (Fin.last k)) = p := (lastEquiv k).apply_symm_apply p

private lemma sameUpTo_full {k : ℕ} {p q : Arrival (k + 1)}
    (h : SameUpTo p q (Fin.last k)) : p = q := by
  let f : Fin (k + 1) ≃o Fin (k + 1) :=
    OrderIso.ofRelIsoLT ⟨p.symm.trans q, fun {a b} => by
      simpa using (h (p.symm a) (p.symm b) (Fin.le_last _) (Fin.le_last _)).symm⟩
  apply Equiv.ext
  intro i
  have he := Fin.coe_orderIso_apply f (p i)
  apply Fin.ext
  simpa [f, OrderIso.ofRelIsoLT] using he.symm

private lemma twoRule_adapted (c k : ℕ) : Adapted (twoRule c k) := by
  induction k with
  | zero =>
    intro p q i
    exact i.elim0
  | succ k ih =>
    intro p q i
    refine Fin.lastCases (fun h => ?_) (fun j h => ?_) i
    · rw [sameUpTo_full h]
    · simp only [twoRule, Fin.lastCases_castSucc]
      apply ih
      intro a b ha hb
      have hh := h a.castSucc b.castSucc (by simpa using ha) (by simpa using hb)
      rw [← eraseLast_apply p a, ← eraseLast_apply p b, ← eraseLast_apply q a, ← eraseLast_apply q b,
        Fin.succAbove_lt_succAbove_iff, Fin.succAbove_lt_succAbove_iff] at hh
      exact hh

@[simp] private lemma restrict_twoRule (c k : ℕ) :
    restrict (twoRule c (k + 1)) = twoRule c k := by
  funext p i
  simp [restrict, twoRule]

@[simp] private lemma twoRule_addLast (c k : ℕ) (p : Arrival k) (r : Fin (k + 1)) :
    twoRule c (k + 1) (addLast p r) (Fin.last k) =
      if c ≤ k then acceptTwo r (pickedRanks (twoRule c k) p) else false := by
  simp [twoRule]

private lemma pickedRanks_twoRule_empty {c k : ℕ} (hk : k ≤ c) (p : Arrival k) :
    pickedRanks (twoRule c k) p = [] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← addLast_eraseLast p, pickedRanks_addLast (twoRule_adapted _ _), restrict_twoRule,
      twoRule_addLast, ih (by omega), if_neg (show ¬c ≤ k by omega)]
    rfl

private noncomputable def pairScore {k : ℕ} (F W V : ℝ) : List (Fin k) → ℝ
  | [] => F
  | [a] => if edge a then W else 0
  | a :: b :: _ => if opposite a b then V else 0

private def insertRanks {k : ℕ} (l : List (Fin k)) (r : Fin (k + 1)) (b : Bool) : List (Fin (k + 1)) :=
  l.map r.succAbove ++ (if b then [r] else [])

private noncomputable def anyChoice {k : ℕ} (F W V : ℝ) (l : List (Fin k)) (r : Fin (k + 1)) : ℝ :=
  match l with
  | [] => if edge r then max F W else F
  | [a] => if edge a then
      if (low a ∧ high r) ∨ (high a ∧ low r) then max W V
      else if edge r then 0 else W
    else 0
  | a :: b :: _ => if opposite a b ∧ ¬ edge r then V else 0

private lemma score_le_anyChoice {k : ℕ} (hk : 2 ≤ k) (F W V : ℝ)
    (hF : 0 ≤ F) (hW : 0 ≤ W) (l : List (Fin k)) (r : Fin (k + 1)) (b : Bool) :
    pairScore F W V (insertRanks l r b) ≤ anyChoice F W V l r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  cases l with
  | nil =>
    cases b <;> by_cases he : edge r <;>
      simp [insertRanks, pairScore, anyChoice, he, hF]
  | cons a t =>
    have hn (h : low a) : ¬high a := not_high_of_low hk h
    have hr (h : low r) : ¬high r := not_high_of_low (by omega) h
    cases t with
    | nil =>
      cases b <;> by_cases hl : low a <;> by_cases hh : high a <;>
        by_cases rl : low r <;> by_cases rh : high r <;>
        simp_all [pairScore, insertRanks, anyChoice, edge, opposite, low_succAbove, high_succAbove]
    | cons a' t =>
      have he : opposite (r.succAbove a) (r.succAbove a') ↔ opposite a a' ∧ ¬ edge r := by
        simp only [opposite, edge, low_succAbove, high_succAbove]
        tauto
      cases b <;> simp [pairScore, insertRanks, anyChoice, he]

private lemma score_acceptTwo {k : ℕ} (hk : 2 ≤ k) (F W V : ℝ)
    (hFW : F ≤ W) (hWV : W ≤ V) (l : List (Fin k)) (r : Fin (k + 1)) :
    pairScore F W V (insertRanks l r (acceptTwo r l)) = anyChoice F W V l r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  cases l with
  | nil =>
    by_cases he : edge r <;> simp [insertRanks, pairScore, anyChoice, acceptTwo, he, max_eq_right hFW]
  | cons a t =>
    have hn (h : low a) : ¬high a := not_high_of_low hk h
    have hr (h : low r) : ¬high r := not_high_of_low (by omega) h
    cases t with
    | nil =>
      by_cases hl : low a <;> by_cases hh : high a <;>
        by_cases rl : low r <;> by_cases rh : high r <;>
        simp_all [pairScore, insertRanks, anyChoice, edge, opposite, low_succAbove, high_succAbove,
          acceptTwo]
    | cons a' t =>
      have he : opposite (r.succAbove a) (r.succAbove a') ↔ opposite a a' ∧ ¬ edge r := by
        simp only [opposite, edge, low_succAbove, high_succAbove]
        tauto
      simp [pairScore, insertRanks, anyChoice, acceptTwo, he]

/-- Scaling by `N * (N - 1)` makes the payoff for holding both current extremes `k * (k - 1)`. -/
private noncomputable def pairProduct (k : ℕ) : ℝ := (k : ℝ) * ((k : ℝ) - 1)

private lemma pairProduct_nonneg (k : ℕ) : 0 ≤ pairProduct k := by
  cases k with
  | zero => norm_num [pairProduct]
  | succ k => simp only [pairProduct, Nat.cast_succ, add_sub_cancel_right]; positivity

private noncomputable def meanChoice {k : ℕ} (F W V : ℝ) : List (Fin k) → ℝ
  | [] => (2 * max F W + ((k : ℝ) - 1) * F) / (k + 1 : ℝ)
  | [a] => if edge a then (max W V + ((k : ℝ) - 1) * W) / (k + 1 : ℝ) else 0
  | a :: b :: _ => if opposite a b then ((k : ℝ) - 1) * V / (k + 1 : ℝ) else 0

private lemma anyChoice_mean {k : ℕ} (hk : 2 ≤ k) (F W V : ℝ) (l : List (Fin k)) :
    (∑ r, anyChoice F W V l r) / (k + 1 : ℝ) = meanChoice F W V l := by
  have h0 : low (0 : Fin (k + 1)) := rfl
  have h1 : high (Fin.last k) := rfl
  have h0' := not_high_of_low (by omega : 2 ≤ k + 1) h0
  have h1' : ¬low (Fin.last k) := fun h => not_high_of_low (by omega) h h1
  cases l with
  | nil =>
    rw [sum_edges (by omega) _ F (fun i hi => by simp [anyChoice, hi])]
    simp only [anyChoice, edge, h0, h1, true_or, or_true, if_true, meanChoice]
    ring
  | cons a t =>
    cases t with
    | nil =>
      by_cases ha : low a
      · have ha' := not_high_of_low hk ha
        rw [sum_edges (by omega) _ W (fun i hi => by
          simp [anyChoice, ha, ha', hi, (not_or.mp hi).2, show edge a from Or.inl ha])]
        simp [anyChoice, meanChoice, ha, ha', edge, h0, h0', h1]
      · by_cases hb : high a
        · rw [sum_edges (by omega) _ W (fun i hi => by
            simp [anyChoice, ha, hb, hi, (not_or.mp hi).1, show edge a from Or.inr hb])]
          simp [anyChoice, meanChoice, ha, hb, edge, h0, h1, h1']
        · simp [anyChoice, meanChoice, edge, ha, hb]
    | cons b t =>
      by_cases hab : opposite a b
      · rw [sum_edges (by omega) _ V (fun i hi => by simp [anyChoice, hab, hi])]
        simp [anyChoice, meanChoice, hab, edge, h0, h1]
      · simp [anyChoice, meanChoice, hab]

private noncomputable def harmonicTail (N k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico (k - 2) (N - 2), ((i + 1 : ℕ) : ℝ)⁻¹

private noncomputable def squareTail (N k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico (k - 2) (N - 2), (((i + 1 : ℕ) : ℝ)⁻¹)^2

private lemma harmonicTail_nonneg (N k : ℕ) : 0 ≤ harmonicTail N k := by
  unfold harmonicTail
  positivity

private lemma squareTail_nonneg (N k : ℕ) : 0 ≤ squareTail N k := by
  unfold squareTail
  positivity

private lemma harmonicTail_antitone (N : ℕ) : Antitone (harmonicTail N) := by
  intro k j h
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    simp only [Finset.mem_Ico] at hi ⊢
    exact ⟨(Nat.sub_le_sub_right h _).trans hi.1, hi.2⟩
  · intro i _ _
    positivity

private lemma tail_step {k N : ℕ} (hk : 2 ≤ k) (hN : k < N) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.Ico (k - 2) (N - 2), f i) =
      f (k - 2) + ∑ i ∈ Finset.Ico (k + 1 - 2) (N - 2), f i := by
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : k - 2 < N - 2)]
  rw [show k - 2 + 1 = k + 1 - 2 by omega]

private lemma harmonicTail_step {k N : ℕ} (hk : 2 ≤ k) (hN : k < N) :
    harmonicTail N k = ((k : ℝ) - 1)⁻¹ + harmonicTail N (k + 1) := by
  unfold harmonicTail
  rw [tail_step hk hN]
  rw [show k - 2 + 1 = k - 1 by omega, Nat.cast_sub (by omega)]
  norm_num

private lemma squareTail_step {k N : ℕ} (hk : 2 ≤ k) (hN : k < N) :
    squareTail N k = (((k : ℝ) - 1)⁻¹)^2 + squareTail N (k + 1) := by
  unfold squareTail
  rw [tail_step hk hN]
  rw [show k - 2 + 1 = k - 1 by omega, Nat.cast_sub (by omega)]
  norm_num

private lemma squareTail_le_sq (N k : ℕ) : squareTail N k ≤ (harmonicTail N k)^2 := by
  unfold squareTail harmonicTail
  rw [pow_two, Finset.sum_mul_sum]
  exact Finset.sum_le_sum fun i hi => by
    rw [pow_two]
    exact Finset.single_le_sum (f := fun j : ℕ => (((i + 1 : ℕ) : ℝ)⁻¹) * (((j + 1 : ℕ) : ℝ)⁻¹))
      (fun j _ => by positivity) hi

/-- After the cutoff, a single viable selection waits for the opposite extreme. -/
private noncomputable def pairWait (N k : ℕ) : ℝ := pairProduct k * harmonicTail N k

/-- With no selection yet, the squared harmonic tail counts ordered pairs of distinct indices after removal of its diagonal. -/
private noncomputable def pairFree (N k : ℕ) : ℝ := pairProduct k *
  ((harmonicTail N k)^2 - squareTail N k)

private lemma pairFree_nonneg (N k : ℕ) : 0 ≤ pairFree N k :=
  mul_nonneg (pairProduct_nonneg _) (sub_nonneg.mpr (squareTail_le_sq _ _))

private lemma pairWait_nonneg (N k : ℕ) : 0 ≤ pairWait N k :=
  mul_nonneg (pairProduct_nonneg _) (harmonicTail_nonneg _ _)

private lemma pairFree_le_wait {N k : ℕ} (h : harmonicTail N k ≤ 1) :
    pairFree N k ≤ pairWait N k := by
  apply mul_le_mul_of_nonneg_left _ (pairProduct_nonneg _)
  have he := mul_le_mul_of_nonneg_right h (harmonicTail_nonneg N k)
  nlinarith [squareTail_nonneg N k]

private lemma pairWait_le_product {N k : ℕ} (h : harmonicTail N k ≤ 1) :
    pairWait N k ≤ pairProduct k := by
  exact mul_le_of_le_one_right (pairProduct_nonneg _) h

private lemma pair_steps {k N : ℕ} (hk : 2 ≤ k) (hN : k < N) :
    (2 * pairWait N (k + 1) + ((k : ℝ) - 1) * pairFree N (k + 1)) / (k + 1 : ℝ) = pairFree N k ∧
    (pairProduct (k + 1) + ((k : ℝ) - 1) * pairWait N (k + 1)) / (k + 1 : ℝ) = pairWait N k ∧
    ((k : ℝ) - 1) * pairProduct (k + 1) / (k + 1 : ℝ) = pairProduct k := by
  have hk' : (0 : ℝ) < (k : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr (by omega))
  have hk'' : (k : ℝ) + 1 ≠ 0 := by positivity
  simp only [pairWait, pairFree, pairProduct, harmonicTail_step hk hN, squareTail_step hk hN,
    Nat.cast_succ]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring


private noncomputable def freeValue (N c : ℕ) (B : ℝ) (k : ℕ) : ℝ :=
  if k < c then B else pairFree N k

private noncomputable def waitValue (N c k : ℕ) : ℝ :=
  if k < c then (k : ℝ) * ((c : ℝ) - 1) else pairWait N k

private lemma waitValue_nonneg {N c k : ℕ} (hc : 2 ≤ c) : 0 ≤ waitValue N c k := by
  unfold waitValue
  split
  · have hc' : (1 : ℝ) ≤ c := Nat.one_le_cast.mpr (by omega)
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hc')
  · exact pairWait_nonneg _ _

private lemma freeValue_nonneg {N c k : ℕ} {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ freeValue N c B k := by
  unfold freeValue
  split
  · exact hB
  · exact pairFree_nonneg _ _

private lemma pairProduct_le {k c : ℕ} (hk : k ≤ c) :
    pairProduct k ≤ (k : ℝ) * ((c : ℝ) - 1) :=
  mul_le_mul_of_nonneg_left (sub_le_sub_right (Nat.cast_le.mpr hk) _) (by positivity)

private lemma waitValue_le {N c k : ℕ} (hc : 2 ≤ c) (hk : k ≤ c) (hH : harmonicTail N c ≤ 1) :
    waitValue N c k ≤ (k : ℝ) * ((c : ℝ) - 1) := by
  obtain h | rfl := hk.lt_or_eq
  · simp [waitValue, h]
  · simpa [waitValue, pairProduct] using pairWait_le_product hH

private lemma freeValue_le {N c k : ℕ} (hk : k ≤ c) (hH : harmonicTail N c ≤ 1) :
    freeValue N c (pairProduct c) k ≤ pairProduct c := by
  obtain h | rfl := hk.lt_or_eq
  · simp [freeValue, h]
  · simpa [freeValue] using (pairFree_le_wait hH).trans (pairWait_le_product hH)

private lemma pairScore_le {k : ℕ} {F W V C : ℝ} (hF : F ≤ C) (hW : W ≤ C) (hV : V ≤ C)
    (hC : 0 ≤ C) (l : List (Fin k)) : pairScore F W V l ≤ C := by
  cases l with
  | nil => exact hF
  | cons a t =>
    cases t with
    | nil => simp only [pairScore]; split <;> assumption
    | cons b t => simp only [pairScore]; split <;> assumption

private lemma meanChoice_after {N c k : ℕ} (hc : 2 ≤ c) (hk : c ≤ k) (hN : k < N)
    (hH : harmonicTail N c ≤ 1) (B : ℝ) (l : List (Fin k)) :
    meanChoice (freeValue N c B (k + 1)) (waitValue N c (k + 1)) (pairProduct (k + 1)) l =
      pairScore (freeValue N c B k) (waitValue N c k) (pairProduct k) l := by
  have hk2 : 2 ≤ k := by omega
  have h := pair_steps hk2 hN
  have hH' := (harmonicTail_antitone N (show c ≤ k + 1 by omega)).trans hH
  simp only [freeValue, waitValue, not_lt_of_ge hk, not_lt_of_ge (show c ≤ k + 1 by omega), if_false]
  cases l with
  | nil => simpa [meanChoice, pairScore, max_eq_right (pairFree_le_wait hH')] using h.1
  | cons a t =>
    cases t with
    | nil => simp [meanChoice, pairScore, max_eq_right (pairWait_le_product hH'), h.2.1]
    | cons b t => simp [meanChoice, pairScore, h.2.2]

private lemma meanChoice_before {N c k : ℕ} (hk : 2 ≤ k) (hc : k < c) (hN : k < N)
    (hH : harmonicTail N c ≤ 1) (l : List (Fin k)) :
    meanChoice (freeValue N c (pairProduct c) (k + 1)) (waitValue N c (k + 1))
        (pairProduct (k + 1)) l ≤
      pairScore (freeValue N c (pairProduct c) k) (waitValue N c k) (pairProduct k) l := by
  have hkc : k + 1 ≤ c := by omega
  have hc' : (1 : ℝ) ≤ c := Nat.one_le_cast.mpr (by omega)
  have he : (0 : ℝ) ≤ (k : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr (by omega))
  have hd : (k : ℝ) + 1 ≠ 0 := by positivity
  have hw := waitValue_le (N := N) (by omega) hkc hH
  have hv := pairProduct_le hkc
  have hle : ((k + 1 : ℕ) : ℝ) * ((c : ℝ) - 1) ≤ pairProduct c :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkc) (sub_nonneg.mpr hc')
  have hf := freeValue_le hkc hH
  simp only [freeValue, waitValue, if_pos hc]
  have hw' : (if k + 1 < c then ((k + 1 : ℕ) : ℝ) * ((c : ℝ) - 1) else pairWait N (k + 1)) =
      waitValue N c (k + 1) := rfl
  have hf' : (if k + 1 < c then pairProduct c else pairFree N (k + 1)) =
      freeValue N c (pairProduct c) (k + 1) := rfl
  rw [hw', hf']
  cases l with
  | nil =>
    simp only [meanChoice, pairScore]
    have hm := max_le hf (hw.trans hle)
    calc
      _ ≤ (2 * pairProduct c + ((k : ℝ) - 1) * pairProduct c) / (k + 1 : ℝ) :=
        div_le_div_of_nonneg_right (add_le_add (by gcongr) (mul_le_mul_of_nonneg_left hf he)) (by positivity)
      _ = _ := by field_simp; ring
  | cons a t =>
    cases t with
    | nil =>
      simp only [meanChoice, pairScore]
      by_cases ha : edge a
      · rw [if_pos ha, if_pos ha]
        set T := ((k + 1 : ℕ) : ℝ) * ((c : ℝ) - 1) with hT
        calc
          _ ≤ (T + ((k : ℝ) - 1) * T) / (k + 1 : ℝ) :=
            div_le_div_of_nonneg_right (add_le_add (max_le hw hv) (mul_le_mul_of_nonneg_left hw he))
              (by positivity)
          _ = _ := by rw [hT, Nat.cast_succ]; field_simp; ring
      · simp [ha]
    | cons b t => simp [meanChoice, pairScore, (pair_steps hk hN).2.2]

private noncomputable def pairPotential (N c : ℕ) (B : ℝ) (k : ℕ) (s : Rule k) (p : Arrival k) : ℝ :=
  if k < 2 then B else
    pairScore (freeValue N c B k) (waitValue N c k) (pairProduct k) (pickedRanks s p)

private lemma pairPotential_step_le {N c k : ℕ} (hc : 2 ≤ c) (hN : k < N)
    (hH : harmonicTail N c ≤ 1) (s : Rule (k + 1)) (hs : Adapted s) (p : Arrival k) :
    (∑ r, pairPotential N c (pairProduct c) (k + 1) s (addLast p r)) / (k + 1 : ℝ) ≤
      pairPotential N c (pairProduct c) k (restrict s) p := by
  by_cases hk : 2 ≤ k
  · simp only [pairPotential, not_lt_of_ge hk, not_lt_of_ge (show 2 ≤ k + 1 by omega), if_false]
    calc
      _ ≤ (∑ r, anyChoice (freeValue N c (pairProduct c) (k + 1)) (waitValue N c (k + 1))
          (pairProduct (k + 1)) (pickedRanks (restrict s) p) r) / (k + 1 : ℝ) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply Finset.sum_le_sum
        intro r _
        rw [pickedRanks_addLast hs]
        exact score_le_anyChoice hk _ _ _ (freeValue_nonneg (pairProduct_nonneg _))
          (waitValue_nonneg hc) _ _ _
      _ ≤ _ := by
        rw [anyChoice_mean hk]
        by_cases h : k < c
        · exact meanChoice_before hk h hN hH _
        · exact (meanChoice_after hc (Nat.le_of_not_gt h) hN hH _ _).le
  · rw [pairPotential, if_pos (by omega : k < 2)]
    have hk' : k + 1 ≤ c := by omega
    have hc' : (1 : ℝ) ≤ c := Nat.one_le_cast.mpr (by omega)
    have hle : ((k + 1 : ℕ) : ℝ) * ((c : ℝ) - 1) ≤ pairProduct c :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk') (sub_nonneg.mpr hc')
    have hpos : (k : ℝ) + 1 ≠ 0 := by positivity
    have he (r : Fin (k + 1)) :
        pairPotential N c (pairProduct c) (k + 1) s (addLast p r) ≤ pairProduct c := by
      unfold pairPotential
      split
      · rfl
      · exact pairScore_le (freeValue_le hk' hH) ((waitValue_le hc hk' hH).trans hle)
          ((pairProduct_le hk').trans hle) (pairProduct_nonneg _) _
    calc
      _ ≤ (∑ _ : Fin (k + 1), pairProduct c) / (k + 1 : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ => he r) (by positivity)
      _ = _ := by simp [nsmul_eq_mul, hpos]

private lemma pairPotential_step_eq {N c k : ℕ} (hc : 2 ≤ c) (hN : k < N)
    (hH : harmonicTail N c ≤ 1) (p : Arrival k) :
    (∑ r, pairPotential N c (pairFree N c) (k + 1) (twoRule c (k + 1)) (addLast p r)) /
      (k + 1 : ℝ) =
      pairPotential N c (pairFree N c) k (twoRule c k) p := by
  by_cases hk : k < c
  · have hpos : (k : ℝ) + 1 ≠ 0 := by positivity
    have he (j : ℕ) (hj : j ≤ c) (q : Arrival j) :
        pairPotential N c (pairFree N c) j (twoRule c j) q = pairFree N c := by
      unfold pairPotential
      split
      · rfl
      · rw [pickedRanks_twoRule_empty hj, pairScore]
        obtain h | rfl := hj.lt_or_eq <;> simp [freeValue, *]
    simp [he _ (show k + 1 ≤ c by omega), he _ hk.le, nsmul_eq_mul, hpos]
  · have hkc : c ≤ k := Nat.le_of_not_gt hk
    have hk2 : 2 ≤ k := by omega
    have hH' := (harmonicTail_antitone N (show c ≤ k + 1 by omega)).trans hH
    simp only [pairPotential, not_lt_of_ge hk2, not_lt_of_ge (show 2 ≤ k + 1 by omega), if_false]
    rw [← meanChoice_after hc hkc hN hH, ← anyChoice_mean hk2]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    simp only [pickedRanks_addLast (twoRule_adapted _ _), restrict_twoRule, twoRule_addLast,
      if_pos hkc]
    exact score_acceptTwo hk2 _ _ _ (by
      simpa [freeValue, waitValue, not_lt_of_ge (show c ≤ k + 1 by omega)] using pairFree_le_wait hH')
      (by simpa [waitValue, not_lt_of_ge (show c ≤ k + 1 by omega)] using pairWait_le_product hH') _ _


private lemma pair_goal_pair {N : ℕ} (hN : 2 ≤ N) (a b : Fin N) :
    BestAndWorst N ({a, b} : Finset (Fin N)) ↔ opposite a b := by
  constructor
  · rintro ⟨i, j, hi, hj, he⟩
    have him : i ∈ ({a,b} : Finset (Fin N)) := by rw [he]; simp
    have hjm : j ∈ ({a,b} : Finset (Fin N)) := by rw [he]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at him hjm
    rcases him with rfl | rfl <;> rcases hjm with rfl | rfl
    · omega
    · exact Or.inl ⟨hi, hj⟩
    · exact Or.inr ⟨hj, hi⟩
    · omega
  · rintro (⟨ha, hb⟩ | ⟨hb, ha⟩)
    · exact ⟨a, b, ha, hb, rfl⟩
    · exact ⟨b, a, ha, hb, Finset.pair_comm _ _⟩

private lemma pair_goal_single {N : ℕ} (hN : 2 ≤ N) (a : Fin N) :
    ¬ BestAndWorst N ({a} : Finset (Fin N)) := by
  intro h
  have he : ({a,a} : Finset (Fin N)) = {a} := by simp
  rw [← he, pair_goal_pair hN] at h
  rcases h with ⟨hl, hh⟩ | ⟨hh, hl⟩ <;> exact not_high_of_low hN hl hh

private lemma pair_goal_empty {N : ℕ} : ¬ BestAndWorst N (∅ : Finset (Fin N)) := by
  rintro ⟨i, j, _, _, h⟩
  have he : i ∈ (∅ : Finset (Fin N)) := by rw [h]; simp
  simp at he

private lemma pair_terminal {N c : ℕ} (hN : 2 ≤ N) (hc : c ≤ N) (B : ℝ)
    (s : Rule N) (p : Arrival N) :
    pairPotential N c B N s p =
      if BestAndWorst N (chosenRanks 2 s p) then pairProduct N else 0 := by
  have hw : pairWait N N = 0 := by simp [pairWait, harmonicTail]
  have hf : pairFree N N = 0 := by simp [pairFree, harmonicTail, squareTail]
  simp only [pairPotential, not_lt_of_ge hN, freeValue, waitValue, not_lt_of_ge hc, if_false, hw, hf]
  have he : chosenRanks 2 s p = ((pickedRanks s p).take 2).toFinset := by
    simp only [chosenRanks, pickedRanks, accepts, List.map_take]
  rw [he]
  cases pickedRanks s p with
  | nil => simp [pairScore, pair_goal_empty]
  | cons a t =>
    cases t with
    | nil => simp [pairScore, pair_goal_single hN]
    | cons b t =>
      simp [pairScore, pair_goal_pair hN]

private lemma pair_terminal_avg {N c : ℕ} (hN : 2 ≤ N) (hc : c ≤ N) (B : ℝ) (s : Rule N) :
    avg N (pairPotential N c B N s) = pairProduct N * (successProb 2 (BestAndWorst N) s : ℝ) := by
  rw [successProb_eq_avg]
  have he : pairPotential N c B N s =
      (fun p => pairProduct N * (if BestAndWorst N (chosenRanks 2 s p) then 1 else 0)) := by
    funext p
    rw [pair_terminal hN hc]
    split <;> simp
  rw [he]
  unfold avg
  rw [← Finset.mul_sum, mul_div_assoc]

/-- The cutoff rule gives the lower bound, and the same continuation values bound all adapted rules above. -/
private lemma pair_opt_bounds {N c : ℕ} (hc : 2 ≤ c) (hcN : c ≤ N)
    (hH : harmonicTail N c ≤ 1) :
    pairFree N c / pairProduct N ≤ optValue 2 (BestAndWorst N) ∧
      optValue 2 (BestAndWorst N) ≤ pairProduct c / pairProduct N := by
  have hN : 2 ≤ N := hc.trans hcN
  have hNp : 0 < pairProduct N := by
    unfold pairProduct
    exact mul_pos (by positivity) (sub_pos.mpr (Nat.one_lt_cast.mpr (by omega)))
  constructor
  · have hverify (k : ℕ) (hk : k ≤ N) :
        avg k (pairPotential N c (pairFree N c) k (twoRule c k)) = pairFree N c := by
      induction k with
      | zero => simp [avg, pairPotential]
      | succ k ih =>
        rw [avg_succ]
        simpa only [pairPotential_step_eq hc (by omega : k < N) hH] using ih (by omega)
    have h := hverify N le_rfl
    rw [pair_terminal_avg hN hcN] at h
    have he : pairFree N c / pairProduct N = (successProb 2 (BestAndWorst N) (twoRule c N) : ℝ) := by
      rw [← h, mul_div_cancel_left₀ _ hNp.ne']
    rw [he]
    exact opt_ge_rule (twoRule_adapted _ _)
  · have hverify (k : ℕ) (hk : k ≤ N) (s : Rule k) (hs : Adapted s) :
        avg k (pairPotential N c (pairProduct c) k s) ≤ pairProduct c := by
      induction k with
      | zero => simp [avg, pairPotential]
      | succ k ih =>
        rw [avg_succ]
        exact (avg_mono (pairPotential_step_le hc (by omega) hH s hs)).trans
          (ih (by omega) _ (adapted_restrict hs))
    apply opt_le
    intro s hs
    have h := hverify N le_rfl s hs
    rw [pair_terminal_avg hN hcN, mul_comm] at h
    exact (le_div_iff₀ hNp).mpr h

private lemma harmonicTail_eq {N k : ℕ} (h : k ≤ N) :
    harmonicTail N k = (harmonic (N - 2) : ℝ) - (harmonic (k - 2) : ℝ) := by
  unfold harmonic harmonicTail
  push_cast
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.sub_le_sub_right h 2)]
  ring

private lemma squareTail_le {N k : ℕ} (hk : 2 ≤ k) :
    squareTail N k ≤ ((k : ℝ) - 1)⁻¹ * harmonicTail N k := by
  unfold squareTail harmonicTail
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h' : (k : ℝ) ≤ (i : ℝ) + 2 := by
    exact_mod_cast (show k ≤ i + 2 by have := (Finset.mem_Ico.mp hi).1; omega)
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (sub_pos.mpr (Nat.one_lt_cast.mpr (by omega))) (by push_cast; linarith))
    (by positivity)

/-- Rounding `n / e` upward makes the harmonic tail at most one. -/
private noncomputable def cutoff (n : ℕ) : ℕ := ⌈(n : ℝ) * Real.exp (-1)⌉₊

private lemma cutoff_le (n : ℕ) : cutoff n ≤ n := by
  apply Nat.ceil_le.mpr
  apply mul_le_of_le_one_right (by positivity)
  exact (Real.exp_le_one_iff.mpr (by norm_num))

private lemma cutoff_pos {n : ℕ} (hn : 0 < n) : 0 < cutoff n :=
  Nat.ceil_pos.mpr (mul_pos (Nat.cast_pos.mpr hn) (Real.exp_pos _))

private lemma cutoff_harmonic_le {n : ℕ} (hn : 0 < n) :
    harmonicTail (n + 2) (cutoff n + 2) ≤ 1 := by
  have hc := cutoff_le n
  have hcp : (0 : ℝ) < cutoff n := Nat.cast_pos.mpr (cutoff_pos hn)
  have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hbound : Real.log (n : ℝ) - Real.log (cutoff n : ℝ) ≤ 1 := by
    rw [← Real.log_div hnp.ne' hcp.ne']
    apply (Real.log_le_iff_le_exp (div_pos hnp hcp)).mpr
    apply (div_le_iff₀ hcp).mpr
    calc
      (n : ℝ) = ((n : ℝ) * Real.exp (-1)) * Real.exp 1 := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ (cutoff n : ℝ) * Real.exp 1 := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Real.exp_pos _).le
      _ = _ := mul_comm _ _
  have he := Real.strictAnti_eulerMascheroniSeq'.antitone hc
  change Real.eulerMascheroniSeq' n ≤ Real.eulerMascheroniSeq' (cutoff n) at he
  simp only [Real.eulerMascheroniSeq', hn.ne', (cutoff_pos hn).ne', if_false] at he
  rw [harmonicTail_eq (by omega)]
  simp only [Nat.add_sub_cancel]
  linarith


private lemma cutoff_atTop : Tendsto cutoff atTop atTop := by
  have he := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (Real.exp_pos (-1))
  refine tendsto_atTop.mpr fun k => ?_
  filter_upwards [tendsto_atTop.mp he (k : ℝ)] with n hn
  exact Nat.cast_le.mp (hn.trans (Nat.le_ceil ((n : ℝ) * Real.exp (-1))))

private lemma cutoff_ratio_tendsto :
    Tendsto (fun n : ℕ => (cutoff n : ℝ) / n) atTop (𝓝 (Real.exp (-1))) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x := Real.exp (-1)))
    (show Tendsto (fun n : ℕ => Real.exp (-1) + (n : ℝ)⁻¹) atTop (𝓝 (Real.exp (-1))) by
      simpa using (tendsto_const_nhds (x := Real.exp (-1))).add tendsto_inv_atTop_nhds_zero_nat)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact (le_div_iff₀ (Nat.cast_pos.mpr (by omega))).mpr
      (by rw [mul_comm]; exact Nat.le_ceil _)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    apply (div_le_iff₀ hp).mpr
    rw [add_mul, inv_mul_cancel₀ hp.ne', mul_comm (Real.exp (-1))]
    exact (Nat.ceil_lt_add_one (by positivity)).le

private lemma cutoff_shift_ratio_tendsto {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ => ((cutoff n : ℝ) + a) / ((n : ℝ) + a)) atTop (𝓝 (Real.exp (-1))) := by
  have hz : Tendsto (fun n : ℕ => a * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := a)).mul tendsto_inv_atTop_nhds_zero_nat
  have ht : Tendsto (fun n : ℕ =>
      ((cutoff n : ℝ) / n + a * (n : ℝ)⁻¹) / (1 + a * (n : ℝ)⁻¹)) atTop (𝓝 (Real.exp (-1))) := by
    change Tendsto ((fun n : ℕ => (cutoff n : ℝ) / n + a * (n : ℝ)⁻¹) /
      (fun n : ℕ => 1 + a * (n : ℝ)⁻¹)) atTop _
    simpa using (cutoff_ratio_tendsto.add hz).div ((tendsto_const_nhds (x := (1 : ℝ))).add hz)
      (by norm_num)
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have he : (0 : ℝ) < (n : ℝ) + a := add_pos_of_pos_of_nonneg hp ha
  have he' : (0 : ℝ) < 1 + a * (n : ℝ)⁻¹ := by positivity
  field_simp

private lemma cutoff_product_tendsto :
    Tendsto (fun n : ℕ => pairProduct (cutoff n + 2) / pairProduct (n + 2)) atTop
      (𝓝 (Real.exp (-2))) := by
  have h1 := cutoff_shift_ratio_tendsto (a := 1) (by norm_num)
  have h2 := cutoff_shift_ratio_tendsto (a := 2) (by norm_num)
  have h := h2.mul h1
  rw [← Real.exp_add, show (-1 : ℝ) + -1 = -2 by norm_num] at h
  convert h using 1
  funext n
  unfold pairProduct
  push_cast
  rw [div_mul_div_comm]
  congr 2 <;> ring

private lemma cutoff_harmonic_tendsto :
    Tendsto (fun n => harmonicTail (n + 2) (cutoff n + 2)) atTop (𝓝 1) := by
  have h₁ := Real.tendsto_harmonic_sub_log
  have h₂ := h₁.comp cutoff_atTop
  have h₃ := (Real.continuousAt_log (Real.exp_pos (-1)).ne').tendsto.comp cutoff_ratio_tendsto
  rw [Real.log_exp] at h₃
  have he : Tendsto (fun n : ℕ => ((harmonic n : ℝ) - Real.log n) -
      ((harmonic (cutoff n) : ℝ) - Real.log (cutoff n)) -
      Real.log ((cutoff n : ℝ) / n)) atTop (𝓝 1) := by
    simpa using (h₁.sub h₂).sub h₃
  apply he.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rw [harmonicTail_eq (Nat.add_le_add_right (cutoff_le n) _), Nat.add_sub_cancel, Nat.add_sub_cancel,
    Real.log_div (Nat.cast_ne_zero.mpr (cutoff_pos (by omega)).ne')
      (Nat.cast_ne_zero.mpr (by omega))]
  ring

private lemma cutoff_square_tendsto :
    Tendsto (fun n => squareTail (n + 2) (cutoff n + 2)) atTop (𝓝 0) := by
  have h₀ : Tendsto (fun n : ℕ => ((cutoff n + 2 : ℕ) : ℝ) - 1) atTop atTop := by
    apply tendsto_atTop_mono (f := fun n => (cutoff n : ℝ))
      (fun n => by push_cast; linarith)
    exact tendsto_natCast_atTop_atTop.comp cutoff_atTop
  apply squeeze_zero (fun _ => squareTail_nonneg _ _) (fun _ => squareTail_le (by omega))
  simpa using (tendsto_inv_atTop_zero.comp h₀).mul cutoff_harmonic_tendsto

private lemma cutoff_free_tendsto :
    Tendsto (fun n => pairFree (n + 2) (cutoff n + 2) / pairProduct (n + 2)) atTop
      (𝓝 (Real.exp (-2))) := by
  have h := cutoff_product_tendsto.mul ((cutoff_harmonic_tendsto.pow 2).sub cutoff_square_tendsto)
  simp only [one_pow, sub_zero, mul_one] at h
  apply h.congr
  intro n
  unfold pairFree
  ring

theorem pair_limit :
    Tendsto (fun n : ℕ => optValue 2 (BestAndWorst n)) atTop (𝓝 (Real.exp (-2))) := by
  apply (tendsto_add_atTop_iff_nat 2).mp
  have he : ∀ᶠ n : ℕ in atTop,
      pairFree (n + 2) (cutoff n + 2) / pairProduct (n + 2) ≤ optValue 2 (BestAndWorst (n + 2)) ∧
        optValue 2 (BestAndWorst (n + 2)) ≤ pairProduct (cutoff n + 2) / pairProduct (n + 2) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact pair_opt_bounds (by omega) (Nat.add_le_add_right (cutoff_le n) _) (cutoff_harmonic_le (by omega))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' cutoff_free_tendsto cutoff_product_tendsto
    (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)

end OMA.P_mo_81423

theorem solution :
    (∀ m : ℕ,
      optValue 1 (BestOrWorst (2 * m + 1)) = ((m : ℝ) + 1) / (2 * (m : ℝ) + 1) ∧
      optValue 1 (BestOrWorst (2 * m + 2)) = ((m : ℝ) + 1) / (2 * (m : ℝ) + 1)) ∧
    (∀ n : ℕ, 1 ≤ n →
      Adapted (halfRule n) ∧
      (successProb 1 (BestOrWorst n) (halfRule n) : ℝ) = optValue 1 (BestOrWorst n)) ∧
    Tendsto (fun m : ℕ => optValue 1 (Median (2 * m + 1))) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => optValue 2 (BestAndWorst n)) atTop (𝓝 (Real.exp (-2))) :=
  ⟨OMA.P_mo_81423.bestOrWorst.1, OMA.P_mo_81423.bestOrWorst.2,
    OMA.P_mo_81423.median_limit, OMA.P_mo_81423.pair_limit⟩

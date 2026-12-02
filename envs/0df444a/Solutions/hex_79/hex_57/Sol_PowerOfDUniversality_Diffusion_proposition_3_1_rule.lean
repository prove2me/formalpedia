-- Prove2me | solution 1 for PowerOfDUniversality.Diffusion.proposition_3_1_rule
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T09:13:48.053593+00:00
-- url     : https://prove2.me/submissions/36e47304-ecbf-4470-b1a8-a8a34bc76975

import Mathlib
import Definitions.hex_2d.hex_89.Def_PowerOfDUniversality_Diffusion_Loss

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion.Prop31D

open PowerOfDUniversality.Diffusion

lemma le_orderedLen_iff (N : ℕ) (b : ℕ∞) (Q : ℕ → ℕ) (hQ : IsOccupancy N b Q)
    (c : ℕ) (hc1 : 1 ≤ c) (hcN : c ≤ N) (i : ℕ) :
    i ≤ orderedLen N Q c ↔ N + 1 ≤ Q i + c := by
  obtain ⟨h0, hanti, _, M, hM⟩ := hQ
  have hbdd : BddAbove {i : ℕ | N + 1 ≤ Q i + c} := by
    refine ⟨M, fun j hj => ?_⟩
    by_contra h
    push Not at h
    have := hM j h.le
    simp only [Set.mem_ofPred_eq] at hj
    omega
  have hne : ({i : ℕ | N + 1 ≤ Q i + c}).Nonempty := ⟨0, by simp [h0]; omega⟩
  constructor
  · intro hi
    have hmem := Nat.sSup_mem hne hbdd
    have := hanti hi
    simp only [Set.mem_ofPred_eq] at hmem
    unfold orderedLen at this
    omega
  · intro hi
    exact le_csSup hbdd hi

lemma orderedLen_le_b (N : ℕ) (b : ℕ∞) (Q : ℕ → ℕ) (hQ : IsOccupancy N b Q)
    (c : ℕ) (hc1 : 1 ≤ c) (hcN : c ≤ N) : ((orderedLen N Q c : ℕ) : ℕ∞) ≤ b := by
  by_contra h
  push Not at h
  have h1 := (le_orderedLen_iff N b Q hQ c hc1 hcN (orderedLen N Q c)).mp le_rfl
  have h2 := hQ.2.2.1 _ h
  omega

lemma arrive_apply (b : ℕ∞) (N : ℕ) (Q : ℕ → ℕ) (c : ℕ) (i : ℕ) :
    arrive b N Q c i = Q i +
      (if ((orderedLen N Q c : ℕ) : ℕ∞) < b ∧ i = orderedLen N Q c + 1 then 1 else 0) := by
  unfold arrive
  by_cases h : ((orderedLen N Q c : ℕ) : ℕ∞) < b
  · rw [if_pos h]
    by_cases hi : i = orderedLen N Q c + 1
    · subst hi; simp [h]
    · rw [Function.update_of_ne hi, if_neg (fun e => hi e.2)]; simp
  · rw [if_neg h, if_neg (fun e => h e.1)]; simp

lemma depart_apply (N : ℕ) (Q : ℕ → ℕ) (k : ℕ) (i : ℕ) :
    depart N Q k i = Q i -
      (if 1 ≤ orderedLen N Q k ∧ i = orderedLen N Q k then 1 else 0) := by
  unfold depart
  by_cases h : 1 ≤ orderedLen N Q k
  · rw [if_pos h]
    by_cases hi : i = orderedLen N Q k
    · subst hi; simp [h]
    · rw [Function.update_of_ne hi, if_neg (fun e => hi e.2)]; simp
  · rw [if_neg h, if_neg (fun e => h e.1)]; simp

lemma occ_arrive (N : ℕ) (b : ℕ∞) (Q : ℕ → ℕ) (hQ : IsOccupancy N b Q)
    (c : ℕ) (hc1 : 1 ≤ c) (hcN : c ≤ N) : IsOccupancy N b (arrive b N Q c) := by
  obtain ⟨I, hI⟩ : ∃ I, orderedLen N Q c = I := ⟨_, rfl⟩
  have hl := le_orderedLen_iff N b Q hQ c hc1 hcN
  have f1 := (hl I).mp (le_of_eq hI.symm)
  have f2 : ¬ N + 1 ≤ Q (I + 1) + c := fun h => by have := (hl (I + 1)).mpr h; omega
  obtain ⟨h0, hanti, hzero, M, hM⟩ := hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [arrive_apply, hI, h0]; simp
  · intro i j hij
    show arrive b N Q c j ≤ arrive b N Q c i
    rw [arrive_apply, arrive_apply, hI]
    have := hanti hij
    by_cases hj : j = I + 1
    · subst hj
      by_cases hi : i = I + 1
      · subst hi; exact le_rfl
      · have : Q I ≤ Q i := hanti (by omega)
        split_ifs <;> omega
    · split_ifs <;> omega
  · intro i hi
    rw [arrive_apply, hI, hzero i hi]
    rw [if_neg]
    rintro ⟨h1, rfl⟩
    have : ((I : ℕ∞) + 1) ≤ b := Order.add_one_le_of_lt h1
    push_cast at hi
    exact absurd (lt_of_le_of_lt this hi) (lt_irrefl _)
  · refine ⟨M + I + 2, fun i hi => ?_⟩
    rw [arrive_apply, hI, hM i (by omega)]
    rw [if_neg (fun e => by omega)]

lemma occ_depart (N : ℕ) (b : ℕ∞) (Q : ℕ → ℕ) (hQ : IsOccupancy N b Q)
    (k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N) : IsOccupancy N b (depart N Q k) := by
  obtain ⟨I, hI⟩ : ∃ I, orderedLen N Q k = I := ⟨_, rfl⟩
  have hl := le_orderedLen_iff N b Q hQ k hk1 hkN
  have f1 := (hl I).mp (le_of_eq hI.symm)
  have f2 : ¬ N + 1 ≤ Q (I + 1) + k := fun h => by have := (hl (I + 1)).mpr h; omega
  obtain ⟨h0, hanti, hzero, M, hM⟩ := hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [depart_apply, hI, h0]; split_ifs <;> omega
  · intro i j hij
    show depart N Q k j ≤ depart N Q k i
    rw [depart_apply, depart_apply, hI]
    have := hanti hij
    by_cases hi : i = I
    · subst hi
      by_cases hj : j = i
      · subst hj; exact le_rfl
      · have : Q j ≤ Q (i + 1) := hanti (by omega)
        split_ifs <;> omega
    · split_ifs <;> omega
  · intro i hi
    rw [depart_apply, hzero i hi]
    simp
  · exact ⟨M, fun i hi => by rw [depart_apply, hM i hi]; simp⟩


/-- Tail sum `∑_{i=m}^{K-1} x_i`. -/
def T (K : ℕ) (x : ℕ → ℕ) (m : ℕ) : ℕ := ∑ i ∈ Finset.Ico m K, x i

lemma T_split (K : ℕ) (x : ℕ → ℕ) (m : ℕ) (hm : m < K) : T K x m = x m + T K x (m + 1) := by
  unfold T
  rw [Finset.sum_eq_sum_Ico_succ_bot hm]

lemma T_zero_of_vanish (K : ℕ) (x : ℕ → ℕ) (m : ℕ) (h : ∀ i, m ≤ i → x i = 0) : T K x m = 0 := by
  unfold T
  exact Finset.sum_eq_zero fun i hi => h i (Finset.mem_Ico.mp hi).1

lemma T_congr_K (K K' : ℕ) (x : ℕ → ℕ) (m : ℕ) (hK : ∀ i, K ≤ i → x i = 0) (hKK : K ≤ K') :
    T K x m = T K' x m := by
  unfold T
  by_cases hmK : m ≤ K
  · rw [← Finset.sum_Ico_consecutive _ hmK hKK]
    rw [Finset.sum_eq_zero (s := Finset.Ico K K') fun i hi => hK i (Finset.mem_Ico.mp hi).1,
      add_zero]
  · push Not at hmK
    rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    exact (Finset.sum_eq_zero fun i hi => hK i (by have := (Finset.mem_Ico.mp hi).1; omega)).symm

lemma orderedLen_lt (N : ℕ) (b : ℕ∞) (x : ℕ → ℕ) (hx : IsOccupancy N b x) (c : ℕ) (hc1 : 1 ≤ c)
    (hcN : c ≤ N) (V : ℕ) (hV : ∀ i, V ≤ i → x i = 0) : orderedLen N x c < V := by
  by_contra h
  push Not at h
  have h1 := (le_orderedLen_iff N b x hx c hc1 hcN _).mp le_rfl
  have h2 := hV _ h
  have : x 0 = N := hx.1
  have h3 := hV 0 (by omega)
  omega

lemma T_arrive (b : ℕ∞) (N K : ℕ) (x : ℕ → ℕ) (c m : ℕ) (hI : orderedLen N x c + 1 < K) :
    T K (arrive b N x c) m = T K x m +
      if ((orderedLen N x c : ℕ) : ℕ∞) < b ∧ m ≤ orderedLen N x c + 1 then 1 else 0 := by
  unfold T
  simp_rw [arrive_apply]
  rw [Finset.sum_add_distrib]
  congr 1
  by_cases hb : ((orderedLen N x c : ℕ) : ℕ∞) < b
  · simp only [hb, true_and]
    rw [Finset.sum_ite_eq' (Finset.Ico m K) (orderedLen N x c + 1) (fun _ => 1)]
    simp only [Finset.mem_Ico]
    split_ifs <;> omega
  · simp [hb]

lemma T_depart (b : ℕ∞) (N K : ℕ) (x : ℕ → ℕ) (hx : IsOccupancy N b x) (k m : ℕ) (hk1 : 1 ≤ k)
    (hkN : k ≤ N) (hm : 1 ≤ m) (hI : orderedLen N x k < K) :
    T K (depart N x k) m + (if m ≤ orderedLen N x k then 1 else 0) = T K x m := by
  have hpos : 1 ≤ orderedLen N x k → 1 ≤ x (orderedLen N x k) := by
    intro h1
    have := (le_orderedLen_iff N b x hx k hk1 hkN _).mp le_rfl
    omega
  have key : ∀ i, x i = depart N x k i +
      if 1 ≤ orderedLen N x k ∧ i = orderedLen N x k then 1 else 0 := by
    intro i
    rw [depart_apply]
    split_ifs with h
    · have := hpos h.1; rw [h.2]; omega
    · simp
  unfold T
  conv_rhs => rw [Finset.sum_congr rfl (fun i _ => key i)]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_boole, Nat.cast_id]
  by_cases h : m ≤ orderedLen N x k
  · rw [if_pos h]
    have : (Finset.Ico m K).filter (fun i => 1 ≤ orderedLen N x k ∧ i = orderedLen N x k) =
        {orderedLen N x k} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [this, Finset.card_singleton]
  · rw [if_neg h]
    have : (Finset.Ico m K).filter (fun i => 1 ≤ orderedLen N x k ∧ i = orderedLen N x k) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
    rw [this, Finset.card_empty]

/-- The ordering invariant of Proposition 3.1 for tails truncated at `K`. -/
def Inv (K : ℕ) (x : ℕ → ℕ) (lx : ℕ) (y : ℕ → ℕ) (ly : ℕ) : Prop :=
  ∀ m, 1 ≤ m → T K x m + lx ≤ T K y m + ly

lemma inv_arrive (b : ℕ∞) (N K : ℕ) (x y : ℕ → ℕ) (hx : IsOccupancy N b x)
    (hy : IsOccupancy N b y) (cA cB : ℕ) (h1 : 1 ≤ cA) (h2 : cA ≤ cB) (h3 : cB ≤ N)
    (hvx : ∀ i, K - 1 ≤ i → x i = 0) (hvy : ∀ i, K - 1 ≤ i → y i = 0) (lA lB : ℕ)
    (hinv : Inv K x lA y lB) :
    Inv K (arrive b N x cA) (lA + if ¬ ((orderedLen N x cA : ℕ) : ℕ∞) < b then 1 else 0)
      (arrive b N y cB) (lB + if ¬ ((orderedLen N y cB : ℕ) : ℕ∞) < b then 1 else 0) := by
  intro m hm
  have hIA := orderedLen_lt N b x hx cA h1 (h2.trans h3) _ hvx
  have hIB := orderedLen_lt N b y hy cB (h1.trans h2) h3 _ hvy
  rw [T_arrive b N K x cA m (by omega), T_arrive b N K y cB m (by omega)]
  set IA := orderedLen N x cA with hIAdef
  set IB := orderedLen N y cB with hIBdef
  have hlA := le_orderedLen_iff N b x hx cA h1 (h2.trans h3)
  have hlB := le_orderedLen_iff N b y hy cB (h1.trans h2) h3
  have hm0 := hinv m hm
  -- the key implication: if `m - 1 ≤ IA` and the invariant is tight at `m`, then `m - 1 ≤ IB`
  have key : m - 1 ≤ IA → T K x m + lA = T K y m + lB → m - 1 ≤ IB := by
    intro hmA heq
    rcases Nat.lt_or_ge m 2 with hm2 | hm2
    · omega
    have hprev := hinv (m - 1) (by omega)
    rw [T_split K x (m - 1) (by omega), T_split K y (m - 1) (by omega),
      show m - 1 + 1 = m by omega] at hprev
    have hxy : x (m - 1) ≤ y (m - 1) := by omega
    have := (hlA (m - 1)).mp hmA
    exact (hlB (m - 1)).mpr (by omega)
  by_cases hbA : (IA : ℕ∞) < b
  · -- no overflow in `A`
    simp only [hbA, not_true_eq_false, if_false, true_and, add_zero]
    by_cases hmA : m ≤ IA + 1
    · rw [if_pos hmA]
      rcases Nat.lt_or_ge (T K x m + lA) (T K y m + lB) with hlt | hge
      · split_ifs <;> omega
      · have := key (by omega) (by omega)
        by_cases hbB : (IB : ℕ∞) < b
        · simp only [hbB, true_and, not_true_eq_false, if_false]
          rw [if_pos (by omega)]; omega
        · simp only [hbB, false_and, if_false, not_false_eq_true, if_true]; omega
    · rw [if_neg hmA]
      split_ifs <;> omega
  · -- overflow in `A`: `IA = b`
    simp only [hbA, false_and, if_false, not_false_eq_true, if_true]
    have hIAb : (IA : ℕ∞) ≤ b := orderedLen_le_b N b x hx cA h1 (h2.trans h3)
    have hbeq : b = (IA : ℕ∞) := le_antisymm (not_lt.mp hbA) hIAb
    by_cases hbB : (IB : ℕ∞) < b
    · simp only [hbB, true_and, not_true_eq_false, if_false, add_zero]
      have hIBlt : IB < IA := by rw [hbeq] at hbB; exact_mod_cast hbB
      rcases Nat.lt_or_ge (T K x m + lA) (T K y m + lB) with hlt | hge
      · split_ifs <;> omega
      by_cases hmA : m ≤ IA + 1
      · have := key (by omega) (by omega)
        rw [if_pos (by omega)]; omega
      · -- `m > IA + 1 = b + 1`: all tails from `m` vanish, so `lA = lB`
        push Not at hmA
        have hzx : ∀ i, IA + 1 ≤ i → x i = 0 := fun i hi =>
          hx.2.2.1 i (by rw [hbeq]; exact_mod_cast (show IA < i by omega))
        have hzy : ∀ i, IA + 1 ≤ i → y i = 0 := fun i hi =>
          hy.2.2.1 i (by rw [hbeq]; exact_mod_cast (show IA < i by omega))
        have e1 := T_zero_of_vanish K x m (fun i hi => hzx i (by omega))
        have e2 := T_zero_of_vanish K y m (fun i hi => hzy i (by omega))
        have hpos : 1 ≤ IA := by omega
        have hinvI := hinv IA hpos
        rw [T_split K x IA (by omega), T_split K y IA (by omega),
          T_zero_of_vanish K x _ hzx, T_zero_of_vanish K y _ hzy] at hinvI
        have hfa := (hlA IA).mp le_rfl
        have hfb : IA ≤ IB := (hlB IA).mpr (by omega)
        omega
    · simp only [hbB, false_and, if_false, not_false_eq_true, if_true]
      omega

lemma inv_depart (b : ℕ∞) (N K : ℕ) (x y : ℕ → ℕ) (hx : IsOccupancy N b x)
    (hy : IsOccupancy N b y) (k : ℕ) (h1 : 1 ≤ k) (h3 : k ≤ N)
    (hvx : ∀ i, K - 1 ≤ i → x i = 0) (hvy : ∀ i, K - 1 ≤ i → y i = 0) (lA lB : ℕ)
    (hinv : Inv K x lA y lB) : Inv K (depart N x k) lA (depart N y k) lB := by
  intro m hm
  have hIA := orderedLen_lt N b x hx k h1 h3 _ hvx
  have hIB := orderedLen_lt N b y hy k h1 h3 _ hvy
  have eA := T_depart b N K x hx k m h1 h3 hm (by omega)
  have eB := T_depart b N K y hy k m h1 h3 hm (by omega)
  have hlA := le_orderedLen_iff N b x hx k h1 h3
  have hlB := le_orderedLen_iff N b y hy k h1 h3
  have hm0 := hinv m hm
  by_cases hmB : m ≤ orderedLen N y k
  · rw [if_pos hmB] at eB
    by_cases hmA : m ≤ orderedLen N x k
    · rw [if_pos hmA] at eA; omega
    · rw [if_neg hmA] at eA
      rcases Nat.lt_or_ge (T K x m + lA) (T K y m + lB) with hlt | hge
      · omega
      exfalso
      have hnext := hinv (m + 1) (by omega)
      rw [T_split K x m (by omega), T_split K y m (by omega)] at hge
      have hyx : y m ≤ x m := by omega
      have := (hlB m).mp hmB
      exact hmA ((hlA m).mpr (by omega))
  · rw [if_neg hmB] at eB
    split_ifs at eA <;> omega

/-- The joint induction over events: occupancy, support bound and the ordering invariant. -/
lemma main (b : ℕ∞) (N : ℕ) (posA posB : Mark → ℕ) (QA QB : ℕ → ℕ)
    (hA : IsOccupancy N b QA) (hB : IsOccupancy N b QB) (M : ℕ → Mark) (n : ℕ)
    (hM : ∀ r, 1 ≤ r → r ≤ n →
      ((M r).arrival = true → 1 ≤ posA (M r) ∧ posA (M r) ≤ posB (M r) ∧ posB (M r) ≤ N) ∧
      ((M r).arrival = false → 1 ≤ (M r).pos ∧ (M r).pos ≤ N))
    (V K : ℕ) (hVA : ∀ i, V ≤ i → QA i = 0) (hVB : ∀ i, V ≤ i → QB i = 0) (hK : V + n + 1 ≤ K)
    (h0 : Inv K QA 0 QB 0) :
    ∀ j, j ≤ n →
      IsOccupancy N b (stateAfterRule b N posA QA M j) ∧
      IsOccupancy N b (stateAfterRule b N posB QB M j) ∧
      (∀ i, V + j ≤ i → stateAfterRule b N posA QA M j i = 0) ∧
      (∀ i, V + j ≤ i → stateAfterRule b N posB QB M j i = 0) ∧
      Inv K (stateAfterRule b N posA QA M j) (lossAfterRule b N posA QA M j)
        (stateAfterRule b N posB QB M j) (lossAfterRule b N posB QB M j) := by
  intro j
  induction j with
  | zero => intro _; exact ⟨hA, hB, fun i hi => hVA i (by omega), fun i hi => hVB i (by omega), h0⟩
  | succ j ih =>
    intro hj
    obtain ⟨ox, oy, vx, vy, inv⟩ := ih (by omega)
    obtain ⟨hMa, hMd⟩ := hM (j + 1) (by omega) hj
    set x := stateAfterRule b N posA QA M j
    set y := stateAfterRule b N posB QB M j
    have sx : stateAfterRule b N posA QA M (j + 1) = stepRule b N posA x (M (j + 1)) := rfl
    have sy : stateAfterRule b N posB QB M (j + 1) = stepRule b N posB y (M (j + 1)) := rfl
    have lx : lossAfterRule b N posA QA M (j + 1) = lossAfterRule b N posA QA M j +
        if (M (j + 1)).arrival = true ∧
          ¬ (((orderedLen N x (posA (M (j + 1))) : ℕ) : ℕ∞) < b) then 1 else 0 := rfl
    have ly : lossAfterRule b N posB QB M (j + 1) = lossAfterRule b N posB QB M j +
        if (M (j + 1)).arrival = true ∧
          ¬ (((orderedLen N y (posB (M (j + 1))) : ℕ) : ℕ∞) < b) then 1 else 0 := rfl
    have hvx : ∀ i, K - 1 ≤ i → x i = 0 := fun i hi => vx i (by omega)
    have hvy : ∀ i, K - 1 ≤ i → y i = 0 := fun i hi => vy i (by omega)
    rw [sx, sy, lx, ly]
    by_cases ha : (M (j + 1)).arrival = true
    · obtain ⟨c1, c2, c3⟩ := hMa ha
      simp only [stepRule, ha, if_true, true_and]
      have hIA := orderedLen_lt N b x ox _ c1 (c2.trans c3) _ vx
      have hIB := orderedLen_lt N b y oy _ (c1.trans c2) c3 _ vy
      refine ⟨occ_arrive N b x ox _ c1 (c2.trans c3), occ_arrive N b y oy _ (c1.trans c2) c3,
        ?_, ?_, inv_arrive b N K x y ox oy _ _ c1 c2 c3 hvx hvy _ _ inv⟩
      · intro i hi
        rw [arrive_apply, vx i (by omega), if_neg (fun e => by omega)]
      · intro i hi
        rw [arrive_apply, vy i (by omega), if_neg (fun e => by omega)]
    · have hd : (M (j + 1)).arrival = false := by simpa using ha
      obtain ⟨d1, d2⟩ := hMd hd
      simp only [stepRule, hd, Bool.false_eq_true, if_false, false_and, add_zero]
      refine ⟨occ_depart N b x ox _ d1 d2, occ_depart N b y oy _ d1 d2, ?_, ?_,
        inv_depart b N K x y ox oy _ d1 d2 hvx hvy _ _ inv⟩
      · intro i hi
        rw [depart_apply, vx i (by omega)]; simp
      · intro i hi
        rw [depart_apply, vy i (by omega)]; simp

theorem prop31 (b : ℕ∞) (N : ℕ) (posA posB : Mark → ℕ) (QA QB : ℕ → ℕ)
    (hA : IsOccupancy N b QA) (hB : IsOccupancy N b QB) (M : ℕ → Mark) (n : ℕ)
    (hM : ∀ r, 1 ≤ r → r ≤ n →
      ((M r).arrival = true → 1 ≤ posA (M r) ∧ posA (M r) ≤ posB (M r) ∧ posB (M r) ≤ N) ∧
      ((M r).arrival = false → 1 ≤ (M r).pos ∧ (M r).pos ≤ N))
    (h0 : ∀ m K, 1 ≤ m → (∀ i, K ≤ i → QA i = 0 ∧ QB i = 0) →
      ∑ i ∈ Finset.Ico m K, QA i ≤ ∑ i ∈ Finset.Ico m K, QB i)
    (m K : ℕ) (hm : 1 ≤ m)
    (hK : ∀ i, K ≤ i → stateAfterRule b N posA QA M n i = 0 ∧
      stateAfterRule b N posB QB M n i = 0) :
    ∑ i ∈ Finset.Ico m K, stateAfterRule b N posA QA M n i + lossAfterRule b N posA QA M n ≤
      ∑ i ∈ Finset.Ico m K, stateAfterRule b N posB QB M n i + lossAfterRule b N posB QB M n := by
  obtain ⟨VA, hVA⟩ := hA.2.2.2
  obtain ⟨VB, hVB⟩ := hB.2.2.2
  set V := max VA VB
  have hVA' : ∀ i, V ≤ i → QA i = 0 := fun i hi => hVA i (le_of_max_le_left hi)
  have hVB' : ∀ i, V ≤ i → QB i = 0 := fun i hi => hVB i (le_of_max_le_right hi)
  set K₀ := V + n + 1
  have hinit : Inv K₀ QA 0 QB 0 := by
    intro m' hm'
    simp only [add_zero]
    exact h0 m' K₀ hm' fun i hi => ⟨hVA' i (by omega), hVB' i (by omega)⟩
  obtain ⟨-, -, vx, vy, inv⟩ := main b N posA posB QA QB hA hB M n hM V K₀ hVA' hVB' le_rfl
    hinit n le_rfl
  have hm' := inv m hm
  unfold T at hm'
  have ex := T_congr_K K (max K K₀) (stateAfterRule b N posA QA M n) m (fun i hi => (hK i hi).1)
    (le_max_left _ _)
  have ex' := T_congr_K K₀ (max K K₀) (stateAfterRule b N posA QA M n) m
    (fun i hi => vx i (by omega)) (le_max_right _ _)
  have ey := T_congr_K K (max K K₀) (stateAfterRule b N posB QB M n) m (fun i hi => (hK i hi).2)
    (le_max_left _ _)
  have ey' := T_congr_K K₀ (max K K₀) (stateAfterRule b N posB QB M n) m
    (fun i hi => vy i (by omega)) (le_max_right _ _)
  unfold T at ex ex' ey ey'
  omega

end PowerOfDUniversality.Diffusion.Prop31D

open PowerOfDUniversality.Diffusion in
theorem solution (b : ℕ∞) (N : ℕ) (posA posB : Mark → ℕ) (QA QB : ℕ → ℕ)
    (hA : IsOccupancy N b QA) (hB : IsOccupancy N b QB) (M : ℕ → Mark) (n : ℕ)
    (hM : ∀ r, 1 ≤ r → r ≤ n →
      ((M r).arrival = true → 1 ≤ posA (M r) ∧ posA (M r) ≤ posB (M r) ∧ posB (M r) ≤ N) ∧
      ((M r).arrival = false → 1 ≤ (M r).pos ∧ (M r).pos ≤ N))
    (h0 : ∀ m K, 1 ≤ m → (∀ i, K ≤ i → QA i = 0 ∧ QB i = 0) →
      ∑ i ∈ Finset.Ico m K, QA i ≤ ∑ i ∈ Finset.Ico m K, QB i)
    (m K : ℕ) (hm : 1 ≤ m)
    (hK : ∀ i, K ≤ i → stateAfterRule b N posA QA M n i = 0 ∧
      stateAfterRule b N posB QB M n i = 0) :
    ∑ i ∈ Finset.Ico m K, stateAfterRule b N posA QA M n i + lossAfterRule b N posA QA M n ≤
      ∑ i ∈ Finset.Ico m K, stateAfterRule b N posB QB M n i + lossAfterRule b N posB QB M n :=
  PowerOfDUniversality.Diffusion.Prop31D.prop31 b N posA posB QA QB hA hB M n hM h0 m K hm hK

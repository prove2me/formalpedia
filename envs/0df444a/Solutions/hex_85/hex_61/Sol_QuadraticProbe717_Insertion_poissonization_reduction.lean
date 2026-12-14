-- Prove2me | solution 1 for QuadraticProbe717.Insertion.poissonization_reduction
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-14T00:45:48.854637+00:00
-- url     : https://prove2.me/submissions/6890e264-2b2e-46a4-91ab-4005d7a2bedc

import Definitions.hex_3f.hex_ec.Def_QuadraticProbe717_Insertion_laws
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace Wave14PoissonAux
open QuadraticProbe717.Insertion

lemma insertAlong_superset {α : Type*} [DecidableEq α] (A : Finset α) (probes : List α) :
    A ⊆ insertAlong A probes := by
  unfold insertAlong
  split
  · exact Finset.Subset.refl A
  · rename_i x hx
    exact Finset.subset_insert x A

lemma mem_probeOffsets (n : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) (z : ZMod n) :
    z ∈ probeOffsets n π := by
  show z ∈ ((List.range n).map (fun i => (i : ZMod n) ^ 2)) ++
    ((List.ofFn (fun i : Fin n => π (i.val : ZMod n))).filter
      (fun x => decide (x ∉ (List.range n).map (fun i => (i : ZMod n) ^ 2))))
  by_cases hz : z ∈ (List.range n).map (fun i => (i : ZMod n) ^ 2)
  · exact List.mem_append_left _ hz
  · apply List.mem_append_right
    rw [List.mem_filter]
    constructor
    · have h1 : ∃ i : Fin n, ((i.val : ℕ) : ZMod n) = π.symm z := by
        refine ⟨⟨(π.symm z).val, ZMod.val_lt _⟩, ?_⟩
        exact ZMod.natCast_zmod_val _
      obtain ⟨i, hi⟩ := h1
      have h2 : π ((i.val : ℕ) : ZMod n) = z := by
        rw [hi]
        simp
      rw [List.mem_ofFn]
      exact ⟨i, h2.symm ▸ rfl⟩
    · rw [decide_eq_true_eq]
      exact hz

lemma mem_probeList (n : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) (h z : ZMod n) :
    z ∈ probeList n π h := by
  unfold probeList
  rw [List.mem_map]
  refine ⟨z - h, mem_probeOffsets n π (z - h), ?_⟩
  simp [add_sub_cancel]

lemma length_probeList_le (n : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) (h : ZMod n) :
    (probeList n π h).length ≤ 2 * n := by
  have hsq : ((List.range n).map (fun i => (i : ZMod n) ^ 2)).length = n := by simp
  have hfilt : ((List.ofFn (fun i : Fin n => π (i.val : ZMod n))).filter
      (fun x => decide (x ∉ (List.range n).map (fun i => (i : ZMod n) ^ 2)))).length ≤ n := by
    calc _ ≤ (List.ofFn (fun i : Fin n => π (i.val : ZMod n))).length :=
          List.length_filter_le _ _
    _ = n := List.length_ofFn
  calc (probeList n π h).length = (probeOffsets n π).length := List.length_map _
    _ = ((List.range n).map (fun i => (i : ZMod n) ^ 2)).length +
          ((List.ofFn (fun i : Fin n => π (i.val : ZMod n))).filter
            (fun x => decide (x ∉ (List.range n).map (fun i => (i : ZMod n) ^ 2)))).length :=
        List.length_append
    _ ≤ n + n := Nat.add_le_add (le_of_eq hsq) hfilt
    _ = 2 * n := by ring

lemma findIdx_mono {α : Type*} (p q : α → Bool) (l : List α)
    (hex : ∃ x ∈ l, q x = true) (hle : ∀ x, q x = true → p x = true) :
    l.findIdx p ≤ l.findIdx q := by
  induction l with
  | nil => obtain ⟨x, hx, -⟩ := hex; simp at hx
  | cons a l ih =>
    rw [List.findIdx_cons, List.findIdx_cons]
    by_cases hqa : q a = true
    · simp [hqa, hle a hqa]
    · have hqa' : q a = false := by
        cases hqa2 : q a with
        | false => rfl
        | true => exact absurd hqa2 hqa
      by_cases hpa : p a = true
      · simp [hqa', hpa]
      · have hpa' : p a = false := by
          cases hpa2 : p a with
          | false => rfl
          | true => exact absurd hpa2 hpa
        have hex' : ∃ x ∈ l, q x = true := by
          obtain ⟨x, hx, hqx⟩ := hex
          cases List.mem_cons.mp hx with
          | inl h_eq => subst h_eq; rw [hqa'] at hqx; simp at hqx
          | inr hxmem => exact ⟨x, hxmem, hqx⟩
        have hih := ih hex'
        simp [hqa', hpa']
        omega

lemma insertionCost_mono (n : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n))
    (A B : Finset (ZMod n)) (hAB : A ⊆ B) (h : ZMod n) :
    insertionCost n π A h ≤ insertionCost n π B h := by
  unfold insertionCost
  by_cases hB : B = Finset.univ
  · rw [if_pos hB]
    by_cases hA : A = Finset.univ
    · rw [if_pos hA]
    · rw [if_neg hA]
      have hexA : ∃ z : ZMod n, z ∉ A := by
        by_contra hc
        push Not at hc
        exact hA (Finset.eq_univ_of_forall hc)
      obtain ⟨z, hzA⟩ := hexA
      have hlt := List.findIdx_lt_length_of_exists
        (p := fun x => decide (x ∉ A)) (xs := probeList n π h)
        ⟨z, mem_probeList n π h z, by rw [decide_eq_true_eq]; exact hzA⟩
      have hlen := length_probeList_le n π h
      omega
  · rw [if_neg hB]
    have hA : A ≠ Finset.univ := by
      intro hAeq
      apply hB
      rw [Finset.eq_univ_iff_forall]
      intro x
      exact hAB (hAeq ▸ Finset.mem_univ x)
    rw [if_neg hA]
    apply Nat.add_le_add_right
    apply findIdx_mono
    · have hexB : ∃ z : ZMod n, z ∉ B := by
        by_contra hc
        push Not at hc
        exact hB (Finset.eq_univ_of_forall hc)
      obtain ⟨z, hzB⟩ := hexB
      exact ⟨z, mem_probeList n π h z, by rw [decide_eq_true_eq]; exact hzB⟩
    · intro x hx
      rw [decide_eq_true_eq] at hx ⊢
      exact fun hxA => hx (hAB hxA)

lemma ofFn_snoc_aux {m : ℕ} {α : Type*} (q : Fin m → α) (y : α) :
    List.ofFn (Fin.snoc q y) = List.ofFn q ++ [y] := by
  rw [Fin.snoc_eq_append, List.ofFn_fin_append]
  simp

lemma fixedTime_snoc (n m : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n))
    (q : Fin m → ZMod n) (y : ZMod n) :
    fixedTime n m π (Fin.snoc q y) =
      insertionCost n π (occupied n π (List.ofFn q)) y := by
  unfold fixedTime
  rw [ofFn_snoc_aux]
  have htake : (List.ofFn q ++ [y]).take m = List.ofFn q := by
    simp
  rw [htake, Fin.snoc_last]

lemma occupied_append_singleton (n : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n))
    (l : List (ZMod n)) (y : ZMod n) :
    occupied n π (l ++ [y]) = insertAlong (occupied n π l) (probeList n π y) := by
  unfold occupied
  rw [List.foldl_append]
  rfl

lemma sum_snoc {m : ℕ} (n : ℕ) [NeZero n] (F : (Fin (m + 1) → ZMod n) → ℝ) :
    (∑ h : Fin (m + 1) → ZMod n, F h) =
      ∑ y : ZMod n, ∑ q : Fin m → ZMod n, F (Fin.snoc q y) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ => ZMod n)) F]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro q _
  rfl

lemma sum_perm3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (F : α → β → γ → ℝ) :
    (∑ x : α, ∑ y : β, ∑ z : γ, F x y z) = ∑ z : γ, ∑ y : β, ∑ x : α, F x y z := by
  calc (∑ x : α, ∑ y : β, ∑ z : γ, F x y z)
      = ∑ y : β, ∑ x : α, ∑ z : γ, F x y z := Finset.sum_comm
    _ = ∑ y : β, ∑ z : γ, ∑ x : α, F x y z :=
        Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ z : γ, ∑ y : β, ∑ x : α, F x y z := Finset.sum_comm

lemma fixedTail_eq_sum_div (n m : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) (k : ℕ) :
    fixedTail n m π k =
      (∑ h : Fin (m + 1) → ZMod n, if k < fixedTime n m π h then (1 : ℝ) else 0) /
        (n : ℝ) ^ (m + 1) := by
  unfold fixedTail
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

lemma sum_fixed_eq (n m : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) (k : ℕ) :
    (∑ h : Fin (m + 1) → ZMod n, if k < fixedTime n m π h then (1 : ℝ) else 0) =
      ∑ q : Fin m → ZMod n, ∑ y : ZMod n,
        if k < insertionCost n π (occupied n π (List.ofFn q)) y then (1 : ℝ) else 0 := by
  rw [sum_snoc n (fun h => if k < fixedTime n m π h then (1 : ℝ) else 0)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro y _
  rw [fixedTime_snoc]

lemma sum_fixed_succ_eq (n m : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) (k : ℕ) :
    (∑ h : Fin ((m + 1) + 1) → ZMod n, if k < fixedTime n (m + 1) π h then (1 : ℝ) else 0) =
      ∑ q : Fin m → ZMod n, ∑ y : ZMod n, ∑ x : ZMod n,
        if k < insertionCost n π (occupied n π (List.ofFn q ++ [y])) x then (1 : ℝ) else 0 := by
  have step1 : (∑ h : Fin ((m + 1) + 1) → ZMod n, if k < fixedTime n (m + 1) π h then (1 : ℝ) else 0) =
      ∑ x : ZMod n, ∑ y : ZMod n, ∑ q : Fin m → ZMod n,
        if k < insertionCost n π (occupied n π (List.ofFn q ++ [y])) x then (1 : ℝ) else 0 := by
    rw [sum_snoc n (fun h => if k < fixedTime n (m + 1) π h then (1 : ℝ) else 0)]
    apply Finset.sum_congr rfl
    intro x _
    rw [sum_snoc n (fun p => if k < fixedTime n (m + 1) π (Fin.snoc p x) then (1 : ℝ) else 0)]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro q _
    rw [fixedTime_snoc, ofFn_snoc_aux]
  rw [step1]
  exact sum_perm3 (fun x y q => if k < insertionCost n π (occupied n π (List.ofFn q ++ [y])) x then (1 : ℝ) else 0)

lemma ind_le_of_le {a b k : ℕ} (h : a ≤ b) :
    (if k < a then (1 : ℝ) else 0) ≤ (if k < b then (1 : ℝ) else 0) := by
  by_cases h1 : k < a
  · have h2 : k < b := lt_of_lt_of_le h1 h
    rw [if_pos h1, if_pos h2]
  · rw [if_neg h1]
    split_ifs <;> norm_num

lemma occupied_append_superset (n m : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n))
    (q : Fin m → ZMod n) (y : ZMod n) :
    occupied n π (List.ofFn q) ⊆ occupied n π (List.ofFn q ++ [y]) := by
  rw [occupied_append_singleton]
  exact insertAlong_superset _ _

lemma sum_fixed_succ_ge (n m : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) (k : ℕ) :
    (n : ℝ) * (∑ h : Fin (m + 1) → ZMod n, if k < fixedTime n m π h then (1 : ℝ) else 0) ≤
      ∑ h : Fin ((m + 1) + 1) → ZMod n, if k < fixedTime n (m + 1) π h then (1 : ℝ) else 0 := by
  have hBad : ∀ (q : Fin m → ZMod n) (y : ZMod n),
      (∑ x : ZMod n, if k < insertionCost n π (occupied n π (List.ofFn q)) x then (1 : ℝ) else 0) ≤
        ∑ x : ZMod n, if k < insertionCost n π (occupied n π (List.ofFn q ++ [y])) x then (1 : ℝ) else 0 := by
    intro q y
    apply Finset.sum_le_sum
    intro x _
    exact ind_le_of_le (insertionCost_mono n π _ _ (occupied_append_superset n m π q y) x)
  calc (n : ℝ) * (∑ h : Fin (m + 1) → ZMod n, if k < fixedTime n m π h then (1 : ℝ) else 0)
      = ∑ q : Fin m → ZMod n, ∑ y : ZMod n, ∑ x : ZMod n,
          if k < insertionCost n π (occupied n π (List.ofFn q)) x then (1 : ℝ) else 0 := by
        rw [sum_fixed_eq n m π k]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ q : Fin m → ZMod n, ∑ y : ZMod n, ∑ x : ZMod n,
          if k < insertionCost n π (occupied n π (List.ofFn q ++ [y])) x then (1 : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro q _
        apply Finset.sum_le_sum
        intro y _
        exact hBad q y
    _ = ∑ h : Fin ((m + 1) + 1) → ZMod n, if k < fixedTime n (m + 1) π h then (1 : ℝ) else 0 :=
        (sum_fixed_succ_eq n m π k).symm

lemma fixedTail_succ_le (n m : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) (k : ℕ) :
    fixedTail n m π k ≤ fixedTail n (m + 1) π k := by
  rw [fixedTail_eq_sum_div n m π k, fixedTail_eq_sum_div n (m + 1) π k]
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hsum := sum_fixed_succ_ge n m π k
  have hpow : (n : ℝ) ^ (m + 1 + 1) = (n : ℝ) * (n : ℝ) ^ (m + 1) := pow_succ' _ _
  rw [hpow]
  calc (∑ h : Fin (m + 1) → ZMod n, if k < fixedTime n m π h then (1 : ℝ) else 0) /
        (n : ℝ) ^ (m + 1)
      = ((n : ℝ) * (∑ h : Fin (m + 1) → ZMod n, if k < fixedTime n m π h then (1 : ℝ) else 0)) /
          ((n : ℝ) * (n : ℝ) ^ (m + 1)) := by
        rw [mul_div_mul_left _ _ hn.ne']
    _ ≤ (∑ h : Fin ((m + 1) + 1) → ZMod n, if k < fixedTime n (m + 1) π h then (1 : ℝ) else 0) /
          ((n : ℝ) * (n : ℝ) ^ (m + 1)) :=
        (div_le_div_iff_of_pos_right (mul_pos hn (pow_pos hn _))).mpr hsum

lemma fixedTail_mono (n : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) (k : ℕ)
    {m r : ℕ} (h : m ≤ r) :
    fixedTail n m π k ≤ fixedTail n r π k := by
  induction r, h using Nat.le_induction with
  | base => exact le_refl _
  | succ r hr ih => exact le_trans ih (fixedTail_succ_le n r π k)

lemma fixedTail_nonneg (n m : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) (k : ℕ) :
    0 ≤ fixedTail n m π k := by
  rw [fixedTail_eq_sum_div n m π k]
  apply div_nonneg _ (pow_nonneg (Nat.cast_nonneg n) _)
  apply Finset.sum_nonneg
  intro h _
  split_ifs <;> norm_num

lemma fixedTail_le_one (n m : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) (k : ℕ) :
    fixedTail n m π k ≤ 1 := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hcard : (Finset.univ.filter (fun h : Fin (m + 1) → ZMod n => k < fixedTime n m π h)).card ≤
      n ^ (m + 1) := by
    calc (Finset.univ.filter (fun h : Fin (m + 1) → ZMod n => k < fixedTime n m π h)).card
        ≤ Finset.univ.card := Finset.card_filter_le _ _
      _ = n ^ (m + 1) := by simp [Fintype.card_pi]
  unfold fixedTail
  rw [div_le_one (pow_pos hn _)]
  exact_mod_cast hcard

noncomputable def poissonWeight (m r : ℕ) : ℝ :=
  Real.exp (-(m : ℝ)) * (m : ℝ) ^ r / (Nat.factorial r : ℝ)

lemma poissonWeight_nonneg (m r : ℕ) : 0 ≤ poissonWeight m r := by
  unfold poissonWeight
  positivity

lemma hasSum_poissonWeight (m : ℕ) : HasSum (poissonWeight m) 1 := by
  have h := ProbabilityTheory.hasSum_one_poissonMeasure (m : ℝ≥0)
  have hfun : poissonWeight m =
      fun r => Real.exp (-(((m : ℝ≥0) : ℝ))) * (((m : ℝ≥0) : ℝ)) ^ r / (Nat.factorial r : ℝ) := by
    funext r
    simp [poissonWeight]
  rw [hfun]
  exact h

lemma summable_poissonWeight (m : ℕ) : Summable (poissonWeight m) :=
  (hasSum_poissonWeight m).summable

lemma tsum_poissonWeight (m : ℕ) : ∑' r, poissonWeight m r = 1 :=
  (hasSum_poissonWeight m).tsum_eq

lemma poissonWeight_succ (m r : ℕ) :
    poissonWeight m (r + 1) = poissonWeight m r * ((m : ℝ) / ((r : ℝ) + 1)) := by
  unfold poissonWeight
  rw [Nat.factorial_succ]
  push_cast
  rw [pow_succ]
  have hr1 : ((Nat.factorial r : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero r
  have hrr : (r : ℝ) + 1 ≠ 0 := by positivity
  field_simp

lemma poissonWeight_pair_le (m : ℕ) (hm : 0 < m) :
    ∀ d : ℕ, d + 1 ≤ m → poissonWeight m (m - (d + 1)) ≤ poissonWeight m (m + d) := by
  intro d
  induction d with
  | zero =>
    intro hm1
    have hm1' : 1 ≤ m := hm1
    have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hm)
    have hEq : poissonWeight m m = poissonWeight m (m - 1) := by
      have h := poissonWeight_succ m (m - 1)
      have hidx : m - 1 + 1 = m := by omega
      rw [hidx] at h
      have hcast : (((m - 1 : ℕ) : ℝ) + 1) = (m : ℝ) := by
        rw [Nat.cast_sub hm1']
        push_cast
        ring
      rw [hcast, div_self hmne, mul_one] at h
      exact h
    show poissonWeight m (m - 1) ≤ poissonWeight m m
    rw [hEq]
  | succ d ih =>
    intro hd
    have hd1 : d + 1 ≤ m := by omega
    have hd2 : d + 2 ≤ m := hd
    have ih' := ih hd1
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hmne : (m : ℝ) ≠ 0 := ne_of_gt hmpos
    have hfact : (((m - (d + 1) : ℕ) : ℝ)) / (m : ℝ) ≤
        (m : ℝ) / ((m : ℝ) + (d : ℝ) + 1) := by
      rw [Nat.cast_sub hd1]
      push_cast
      rw [div_le_div_iff₀ hmpos (by positivity)]
      nlinarith [sq_nonneg ((d : ℝ) + 1)]
    have e_new_low : poissonWeight m (m - (d + 2)) =
        poissonWeight m (m - (d + 1)) * ((((m - (d + 1) : ℕ) : ℝ)) / (m : ℝ)) := by
      have h := poissonWeight_succ m (m - (d + 2))
      have hidx : m - (d + 2) + 1 = m - (d + 1) := by omega
      rw [hidx] at h
      have hcast2 : (((m - (d + 2) : ℕ) : ℝ) + 1) = (((m - (d + 1) : ℕ) : ℝ)) := by
        rw [Nat.cast_sub hd2, Nat.cast_sub hd1]
        push_cast
        ring
      rw [hcast2] at h
      rw [h]
      have htne : (((m - (d + 1) : ℕ) : ℝ)) ≠ 0 := by
        exact_mod_cast (by omega : m - (d + 1) ≠ 0)
      field_simp
    have e_new_high : poissonWeight m (m + (d + 1)) =
        poissonWeight m (m + d) * ((m : ℝ) / ((m : ℝ) + (d : ℝ) + 1)) := by
      have h := poissonWeight_succ m (m + d)
      have hidx : m + d + 1 = m + (d + 1) := by omega
      rw [hidx] at h
      push_cast at h
      convert h using 3
    calc poissonWeight m (m - (d + 2))
        = poissonWeight m (m - (d + 1)) * ((((m - (d + 1) : ℕ) : ℝ)) / (m : ℝ)) := e_new_low
      _ ≤ poissonWeight m (m + d) * ((m : ℝ) / ((m : ℝ) + (d : ℝ) + 1)) :=
          mul_le_mul ih' hfact (by positivity) (poissonWeight_nonneg m _)
      _ = poissonWeight m (m + (d + 1)) := e_new_high.symm

lemma poissonWeight_tail_ge_half (m : ℕ) (hm : 0 < m) :
    (1 / 2 : ℝ) ≤ ∑' j, poissonWeight m (m + j) := by
  have hsumm := summable_poissonWeight m
  have hsumm_shift : Summable (fun j => poissonWeight m (m + j)) := by
    have h := (summable_nat_add_iff m).mpr hsumm
    simpa only [add_comm m] using h
  have hle_fin : (∑ r ∈ Finset.range m, poissonWeight m r) ≤ ∑' j, poissonWeight m (m + j) := by
    calc (∑ r ∈ Finset.range m, poissonWeight m r)
        = ∑ j ∈ Finset.range m, poissonWeight m (m - 1 - j) :=
          (Finset.sum_range_reflect _ _).symm
      _ ≤ ∑ j ∈ Finset.range m, poissonWeight m (m + j) := by
          apply Finset.sum_le_sum
          intro j hj
          have hjlt : j < m := Finset.mem_range.mp hj
          have hpair := poissonWeight_pair_le m hm j (by omega)
          have hidx : m - (j + 1) = m - 1 - j := by omega
          rwa [hidx] at hpair
      _ ≤ ∑' j, poissonWeight m (m + j) :=
          Summable.sum_le_tsum _ (fun j _ => poissonWeight_nonneg m _) hsumm_shift
  have htotal : (∑ r ∈ Finset.range m, poissonWeight m r) +
      (∑' j, poissonWeight m (m + j)) = 1 := by
    have h := hsumm.sum_add_tsum_nat_add m
    rw [tsum_poissonWeight] at h
    have heq : (∑' j, poissonWeight m (m + j)) = ∑' j, poissonWeight m (j + m) :=
      tsum_congr fun j => by rw [add_comm]
    rw [heq]
    exact h
  linarith

lemma poissonTail_eq (n m : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) (k : ℕ) :
    poissonTail n π (m : ℝ≥0) k =
      ∑' r, poissonWeight m r * fixedTail n r π k := by
  unfold poissonTail
  rw [integral_poissonMeasure]
  apply tsum_congr
  intro r
  simp [poissonWeight]

lemma summable_weight_mul_fixedTail (n m : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) (k : ℕ) :
    Summable (fun r => poissonWeight m r * fixedTail n r π k) := by
  apply Summable.of_norm_bounded (summable_poissonWeight m)
  intro r
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonWeight_nonneg m r),
    abs_of_nonneg (fixedTail_nonneg n r π k)]
  calc poissonWeight m r * fixedTail n r π k
      ≤ poissonWeight m r * 1 :=
        mul_le_mul_of_nonneg_left (fixedTail_le_one n r π k) (poissonWeight_nonneg m r)
    _ = poissonWeight m r := mul_one _

lemma half_mul_fixedTail_le_poissonTail (n m : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n))
    (hm : 0 < m) (k : ℕ) :
    (1 / 2 : ℝ) * fixedTail n m π k ≤ poissonTail n π (m : ℝ≥0) k := by
  rw [poissonTail_eq n m π k]
  have hsumm_above := summable_weight_mul_fixedTail n m π k
  have hterm : ∀ r : ℕ,
      (if m ≤ r then poissonWeight m r * fixedTail n m π k else 0) ≤
        poissonWeight m r * fixedTail n r π k := by
    intro r
    by_cases hr : m ≤ r
    · rw [if_pos hr]
      exact mul_le_mul_of_nonneg_left (fixedTail_mono n π k hr) (poissonWeight_nonneg m r)
    · rw [if_neg hr]
      exact mul_nonneg (poissonWeight_nonneg m r) (fixedTail_nonneg n r π k)
  have hsumm_g : Summable (fun r => if m ≤ r then poissonWeight m r * fixedTail n m π k else 0) := by
    apply Summable.of_norm_bounded hsumm_above
    intro r
    have hnn1 : 0 ≤ (if m ≤ r then poissonWeight m r * fixedTail n m π k else 0) := by
      split_ifs
      · exact mul_nonneg (poissonWeight_nonneg m r) (fixedTail_nonneg n m π k)
      · exact le_refl 0
    rw [Real.norm_eq_abs, abs_of_nonneg hnn1]
    exact hterm r
  have hle := hsumm_g.tsum_le_tsum hterm hsumm_above
  have hg_eq : (∑' r, if m ≤ r then poissonWeight m r * fixedTail n m π k else 0) =
      (∑' j, poissonWeight m (m + j)) * fixedTail n m π k := by
    have h := hsumm_g.sum_add_tsum_nat_add m
    have hzero : (∑ r ∈ Finset.range m,
        if m ≤ r then poissonWeight m r * fixedTail n m π k else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      have hrlt : r < m := Finset.mem_range.mp hr
      simp [show ¬ m ≤ r by omega]
    rw [hzero, zero_add] at h
    rw [← h, ← tsum_mul_right]
    apply tsum_congr
    intro j
    rw [if_pos (by omega : m ≤ j + m), add_comm j m]
  calc (1 / 2 : ℝ) * fixedTail n m π k
      ≤ (∑' j, poissonWeight m (m + j)) * fixedTail n m π k :=
        mul_le_mul_of_nonneg_right (poissonWeight_tail_ge_half m hm) (fixedTail_nonneg n m π k)
    _ = ∑' r, if m ≤ r then poissonWeight m r * fixedTail n m π k else 0 := hg_eq.symm
    _ ≤ ∑' r, poissonWeight m r * fixedTail n r π k := hle

end Wave14PoissonAux

theorem solution (n : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n)) (m : ℕ) (hm : 0 < m) (k : ℕ) :
    QuadraticProbe717.Insertion.fixedTail n m π k ≤
      2 * QuadraticProbe717.Insertion.poissonTail n π (m : ℝ≥0) k := by
  have h := Wave14PoissonAux.half_mul_fixedTail_le_poissonTail n m π hm k
  linarith

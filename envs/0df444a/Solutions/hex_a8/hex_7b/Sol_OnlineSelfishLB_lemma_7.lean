-- Prove2me | solution 1 for OnlineSelfishLB.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:33:10.913158+00:00
-- url     : https://prove2.me/submissions/8b08dd0e-36ac-4fde-aced-219ced8541fb

import Mathlib
import Definitions.hex_dc.hex_8a.Def_OnlineSelfishLB_LevelAlg
import Definitions.hex_27.hex_e4.Def_OnlineSelfishLB_SpeedSizeFeasible

open OnlineSelfishLB Finset
noncomputable section

variable {m n : ℕ} {s : Fin m → ℝ} {p : Fin n → ℝ}

private lemma rnd_pos (x : ℝ) : 0 < roundSpeed x := by
  unfold roundSpeed
  positivity

private lemma rnd_le {x : ℝ} (hx : 0 < x) : roundSpeed x ≤ x := by
  simpa [roundSpeed] using Int.zpow_log_le_self (by decide : 1 < 2) hx

private lemma lt_rnd (x : ℝ) : x < 2 * roundSpeed x := by
  simpa [roundSpeed, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm] using
    Int.lt_zpow_succ_log_self (by decide : 1 < 2) x

private lemma gpos (s : Fin m → ℝ) (k : ℕ) : 0 < groupSpeed s k :=
  div_pos (rnd_pos _) (by positivity)

private lemma fastest (hm : 0 < m) (s : Fin m → ℝ) :
    ∃ i, ∀ k, i ∈ feasibleSet s k ∧ roundSpeed (s i) = groupSpeed s 1 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := s)
  refine ⟨i, fun k => ?_⟩
  simp only [feasibleSet, mem_filter, mem_univ, true_and, groupSpeed, topSpeed, ← hi,
    Nat.sub_self, pow_zero, div_one, and_true]
  exact div_le_self (rnd_pos _).le (one_le_pow₀ (by norm_num))

private lemma upper (s : Fin m → ℝ) (i : Fin m) : s i ≤ 2 * groupSpeed s 1 := by
  simpa [groupSpeed, topSpeed] using
    (le_ciSup (Set.finite_range s).bddAbove i).trans (lt_rnd (⨆ i, s i)).le

private lemma level_bounds (s : Fin m → ℝ) (l x : ℝ) :
    1 ≤ jobLevel s l x ∧ jobLevel s l x ≤ numGroups m ∧
    (jobLevel s l x ≠ 1 → x ≤ groupSpeed s (jobLevel s l x) * l) ∧
    (jobLevel s l x < numGroups m → groupSpeed s (jobLevel s l x) / 2 * l < x) := by
  classical
  let P := fun k => x ≤ groupSpeed s k * l
  let a := Nat.findGreatest P (numGroups m)
  change 1 ≤ max 1 a ∧ max 1 a ≤ numGroups m ∧ (max 1 a ≠ 1 → P (max 1 a)) ∧ _
  have ha : a ≤ numGroups m := Nat.findGreatest_le _
  refine ⟨le_max_left _ _, max_le (by unfold numGroups; omega) ha, ?_, ?_⟩
  · intro h
    rw [max_eq_right (by omega : 1 ≤ a)]
    exact Nat.findGreatest_of_ne_zero rfl (show a ≠ 0 by omega)
  · intro hk
    let k := jobLevel s l x
    have hk1 : 1 ≤ k := le_max_left _ _
    have hk2 : a ≤ k := le_max_right _ _
    have he : groupSpeed s (k+1) = groupSpeed s k / 2 := by
      unfold groupSpeed
      rw [Nat.add_sub_cancel, ← div_mul_eq_div_div, ← pow_succ, Nat.sub_add_cancel hk1]
    change groupSpeed s k / 2 * l < x
    rw [← he]
    exact lt_of_not_ge (show ¬ P (k+1) from Nat.findGreatest_is_greatest
      (show a < k+1 by omega) hk)

private lemma until_bounds {l v : ℝ} (hl : 0 < l) (hv : l < v) :
    2*l ≤ doubleUntil l v ∧ v ≤ doubleUntil l v ∧ doubleUntil l v ≤ 2*v := by
  classical
  obtain ⟨z,hz⟩ := pow_unbounded_of_one_lt (v/l) (by norm_num : (1:ℝ) < 2)
  have h : ∃ z : ℕ, v ≤ l * 2^z := ⟨z, by rw [mul_comm]; exact ((div_lt_iff₀ hl).mp hz).le⟩
  unfold doubleUntil
  rw [dif_pos h]
  have hi := Nat.find_spec h
  cases he : Nat.find h with
  | zero => rw [he, pow_zero, mul_one] at hi; exact (not_lt.mpr hi hv).elim
  | succ t =>
    have ht := lt_of_not_ge (Nat.find_min h (show t < Nat.find h by omega))
    rw [he] at hi
    refine ⟨?_, hi, ?_⟩
    · rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left (le_self_pow₀ (by norm_num) (by omega)) hl.le
    · rw [pow_succ, ← mul_assoc, mul_comm 2]
      exact mul_le_mul_of_nonneg_right ht.le (by norm_num)

private def earlier {α : Type} [DecidableEq α] (p : Fin n → ℝ) (A : Fin n → α) (S : Finset α) (t : ℕ) :=
  ∑ j : Fin n, if j.val < t ∧ A j ∈ S then p j else 0

private lemma earlier_add {α : Type} [DecidableEq α] (p : Fin n → ℝ) (A : Fin n → α) (S : Finset α)
    (j : Fin n) : earlier p A S (j.val+1) = earlier p A S j.val +
      if A j ∈ S then p j else 0 := by
  unfold earlier
  rw [← sum_ite_eq' univ j (fun i => if A i ∈ S then p i else 0) |>.trans (if_pos (mem_univ j)),
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i = j
  · subst i; simp
  · have : i.val ≠ j.val := fun e => hi (Fin.ext e)
    simp [hi, show i.val < j.val + 1 ↔ i.val < j.val by omega]

private lemma earlier_bound (hp : ∀ j, 0 < p j) (A : Fin n → Fin m) (S : Finset (Fin m))
    (t : ℕ) : earlier p A S t ≤ ∑ i ∈ S, load p A i := by
  unfold earlier load
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [sum_ite_eq]
  split_ifs with h h' h' <;> first | exact le_rfl | exact (hp _).le | tauto

private def unitVec (w : ℝ → ℝ) (s : Fin m → ℝ) (k : ℕ) (i : Fin m) : ℝ :=
  propShare w s (feasibleSet s k) i / roundSpeed (s i)

variable {w : ℝ → ℝ} {N : Finset (Fin m) → (Fin m → ℝ) → ℝ}
  {cap : ℕ → ℝ} {A : Fin n → Fin m} {T : ℝ}

private structure Capacity (s : Fin m → ℝ) (p : Fin n → ℝ) (w : ℝ → ℝ)
    (N : Finset (Fin m) → (Fin m → ℝ) → ℝ) (cap : ℕ → ℝ) (A : Fin n → Fin m) (T : ℝ) : Prop where
  nonneg : 0 ≤ T
  machine : ∀ i, load p A i ≤ s i * T
  top : ∀ k, groupSpeed s 1 ≤ cap k
  norm : ∀ k a, 0 ≤ a → N (feasibleSet s k) (fun i => a * unitVec w s k i) = a / cap k
  work : ∀ k, ∑ i ∈ feasibleSet s k, load p A i ≤ 2 * T * cap k

private lemma Capacity.pos (h : Capacity s p w N cap A T) (k : ℕ) : 0 < cap k :=
  (gpos s 1).trans_le (h.top k)

private lemma Capacity.each (h : Capacity s p w N cap A T) (hp : ∀ j, 0 < p j) (j : Fin n) :
    p j ≤ s (A j) * T := by
  exact (single_le_sum (f := p) (fun _ _ => (hp _).le)
    (show j ∈ univ.filter (fun i => A i = A j) by simp)).trans (h.machine _)

private lemma Capacity.job (h : Capacity s p w N cap A T) (hp : ∀ j, 0 < p j) (j : Fin n) :
    p j / groupSpeed s 1 ≤ 2*T := by
  rw [div_le_iff₀ (gpos s 1)]
  exact (h.each hp j).trans ((mul_le_mul_of_nonneg_right (upper s (A j)) h.nonneg).trans_eq (by ring))

private def label (w : ℝ → ℝ) (N : Finset (Fin m) → (Fin m → ℝ) → ℝ)
    (s : Fin m → ℝ) (p : Fin n → ℝ) (j : Fin n) :=
  if j.val = 0 then 1 else jobLevel s (levelLam w N s (extendSeq p) j.val) (p j)

private def Budget (p : Fin n → ℝ) (d : Fin n → ℕ) (cap : ℕ → ℝ) (m t : ℕ) (l : ℝ)
    (a : ℕ → ℝ) : Prop :=
  ∀ r, r < numGroups m → a r ≤ l * cap r ∧
    earlier p d {r} t ≤ a r + 3*l*cap r

private lemma guess_bound (h : Capacity s p w N cap A T)
    (hp : ∀ j, 0 < p j) (t : ℕ) (ht : t+1 ≤ n) :
    let st := levelStateBefore w N s (extendSeq p) (t+1)
    0 < st.lam ∧ st.lam ≤ 8*T ∧
    ∃ a : ℕ → ℝ, (∀ k, 0 ≤ a k) ∧ (∀ k i, st.C k i = a k * unitVec w s k i) ∧
      (4*T ≤ st.lam → ∀ k, k < numGroups m → a k ≤ earlier p A (feasibleSet s k) (t+1)) ∧
      Budget p (label w N s p) cap m (t+1) st.lam a := by
  classical
  let d := label w N s p
  induction t with
  | zero =>
    let j : Fin n := ⟨0, ht⟩
    simp only [levelStateBefore, show extendSeq p 0 = p j from dif_pos ht]
    refine ⟨div_pos (hp j) (gpos _ _), (h.job hp j).trans (by linarith [h.nonneg]),
      fun _ => 0, fun _ => le_rfl, by simp, ?_, ?_⟩
    · intro _ k _
      exact sum_nonneg fun i _ => by split <;> [exact (hp _).le; exact le_rfl]
    · intro r _
      have hl := div_pos (hp j) (gpos s 1)
      have hv : p j ≤ p j / groupSpeed s 1 * cap r := by
        exact (div_mul_cancel₀ (p j) (gpos s 1).ne').symm.le.trans
          (mul_le_mul_of_nonneg_left (h.top r) hl.le)
      refine ⟨mul_nonneg hl.le (h.pos _).le, ?_⟩
      change earlier p d {r} (j.val+1) ≤ _
      rw [earlier_add, show earlier p d {r} j.val = 0 by simp [j, earlier]]
      split <;> linarith [hp j]
  | succ t ih =>
    let j : Fin n := ⟨t+1, ht⟩
    let st := levelStateBefore w N s (extendSeq p) (t+1)
    obtain ⟨hl,hu,a,ha,hC,hsmall,hbudget⟩ := ih (by omega)
    let k := jobLevel s st.lam (p j)
    let b := fun r => a r + if r = k then p j else 0
    have hb (r) : 0 ≤ b r := add_nonneg (ha _) (by split <;> [exact (hp _).le; exact le_rfl])
    have update : (fun r i => if r = k ∧ i ∈ feasibleSet s k then
        st.C r i + propShare w s (feasibleSet s k) i * p j / roundSpeed (s i)
        else st.C r i) = (fun r i => b r * unitVec w s r i) := by
      funext r i
      rw [show st.C r i = _ from hC r i]
      by_cases hr : r = k
      · subst r
        by_cases hi : i ∈ feasibleSet s k
        · simp only [hi, and_self, ↓reduceIte, b, unitVec]; ring
        · simp [hi, b, unitVec, propShare]
      · simp [hr, b]
    have bound (large : 4*T ≤ st.lam) (r : ℕ) (hr : r < numGroups m) :
        b r ≤ earlier p A (feasibleSet s r) (j.val+1) := by
      rw [earlier_add]
      refine add_le_add (hsmall large r hr) ?_
      by_cases e : r = k
      · subst r
        have low := (level_bounds s st.lam (p j)).2.2.2 hr
        have hi : A j ∈ feasibleSet s k := by
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          by_contra! bad
          have h1 := mul_le_mul_of_nonneg_right
            ((lt_rnd (s (A j))).trans_le (show 2 * roundSpeed (s (A j)) ≤ 2 * groupSpeed s k by linarith)).le h.nonneg
          have h2 := mul_le_mul_of_nonneg_left large (gpos s k).le
          change groupSpeed s k / 2 * st.lam < p j at low
          linarith only [low,h1,h2,h.each hp j]
        simp [hi]
      · simp only [if_neg e]
        split <;> [exact (hp _).le; exact le_rfl]
    have add (r) : earlier p d {r} (j.val+1) = earlier p d {r} j.val +
        if r = k then p j else 0 := by
      have el : d j = k := if_neg (show j.val ≠ 0 by simp [j])
      simp only [earlier_add, el, mem_singleton, eq_comm (a := k)]
    have reset (l : ℝ) (hl' : 2*st.lam ≤ l) (hx : p j / groupSpeed s 1 ≤ l) :
        Budget p d cap m (j.val+1) l (fun _ => 0) := by
      intro r hr
      have hl0 : 0 ≤ l := (mul_nonneg (by norm_num) hl.le).trans hl'
      refine ⟨mul_nonneg hl0 (h.pos r).le, ?_⟩
      rw [add]
      obtain ⟨hr1,hr2⟩ := hbudget r hr
      change a r ≤ st.lam * cap r at hr1
      change earlier p d {r} j.val ≤ a r + 3*st.lam*cap r at hr2
      have hu := ((div_le_iff₀ (gpos s 1)).mp hx).trans (mul_le_mul_of_nonneg_left (h.top r) hl0)
      have hin : (if r = k then p j else 0) ≤ p j := by split <;> [exact le_rfl; exact (hp j).le]
      linarith only [hr1, hr2, hin, hu, mul_le_mul_of_nonneg_right hl' (h.pos r).le]
    have keep (hsafe : k < numGroups m → b k / cap k ≤ st.lam) :
        Budget p d cap m (j.val+1) st.lam b := by
      intro r hr
      obtain ⟨hr1,hr2⟩ := hbudget r hr
      constructor
      · by_cases he : r = k
        · subst r; exact (div_le_iff₀ (h.pos k)).mp (hsafe hr)
        · simpa [b, he] using hr1
      · rw [add]
        unfold b
        change earlier p d {r} j.val ≤ a r + 3*st.lam*cap r at hr2
        linarith only [hr2]
    rw [levelStateBefore, show extendSeq p (t+1) = p j from dif_pos ht]
    unfold levelStep
    dsimp only
    split
    · rename_i hk
      split
      · rename_i big
        obtain ⟨hd,hx,hd'⟩ := until_bounds hl big
        refine ⟨by dsimp; linarith, by dsimp; linarith [h.job hp j, h.nonneg],
          fun _ => 0, fun _ => le_rfl, by simp, ?_, reset _ hd hx⟩
        intro _ r _
        exact sum_nonneg fun i _ => by split <;> [exact (hp _).le; exact le_rfl]
      · rename_i hfit
        have nr := (congrArg (N (feasibleSet s k)) (congrFun update k)).trans (h.norm k _ (hb k))
        split
        · rename_i hover
          have sm : st.lam < 4*T := by
            by_contra! large
            have hk' : k ≤ numGroups m - 1 := hk
            have hwork := (bound large k (by unfold numGroups at hk' ⊢; omega)).trans
              ((earlier_bound hp _ _ _).trans (h.work k))
            have : st.lam < b k / cap k := lt_of_lt_of_eq hover nr
            linarith only [large, this, (div_le_iff₀ (h.pos k)).mpr hwork, h.nonneg]
          refine ⟨mul_pos (by norm_num) hl, by dsimp; change 2 * st.lam ≤ _; linarith,
            fun _ => 0, fun _ => le_rfl, by simp, ?_, reset _ le_rfl ((not_lt.mp hfit).trans ?_)⟩
          · intro _ r _
            exact sum_nonneg fun i _ => by split <;> [exact (hp _).le; exact le_rfl]
          · change st.lam ≤ 2*st.lam; exact le_mul_of_one_le_left hl.le (by norm_num)
        · rename_i safe
          rw [update]
          exact ⟨hl,hu,b,hb,fun _ _ => rfl,bound,keep fun _ => nr.symm.le.trans (not_lt.mp safe)⟩
    · rename_i last
      rw [update]
      refine ⟨hl,hu,b,hb,fun _ _ => rfl,bound,keep ?_⟩
      intro hlt
      exact (last (show k ≤ numGroups m - 1 by omega)).elim

private def speedSum (s : Fin m → ℝ) (k : ℕ) :=
  ∑ i ∈ feasibleSet s k, roundSpeed (s i)

private lemma infinity_capacity (hm : 0 < m) (hs : ∀ i, 0 < s i) (hp : ∀ j, 0 < p j) :
    ∃ A, Capacity s p id alg1Norm (speedSum s) A (optMakespan s p) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨A,hA⟩ := exists_eq_ciInf_of_finite (f := fun A => makespan (completion s p A))
  have hload (i) : load p A i ≤ s i * optMakespan s p := by
    rw [mul_comm, ← div_le_iff₀ (hs i)]
    exact (le_ciSup (Set.finite_range (completion s p A)).bddAbove i).trans_eq hA
  obtain ⟨i₀,hi⟩ := fastest hm s
  have hT : 0 ≤ optMakespan s p := by
    apply nonneg_of_mul_nonneg_right _ (hs i₀)
    exact (sum_nonneg fun j _ => (hp j).le).trans (hload i₀)
  have top (k) : groupSpeed s 1 ≤ speedSum s k := by
    rw [← (hi k).2]
    exact single_le_sum (f := fun i => roundSpeed (s i)) (fun _ _ => (rnd_pos _).le) (hi k).1
  refine ⟨A,hT,hload,top,?_,?_⟩
  · intro k a _
    have he : (feasibleSet s k).Nonempty := ⟨i₀, (hi k).1⟩
    unfold alg1Norm
    rw [dif_pos he]
    have eu (i) (hi : i ∈ feasibleSet s k) : a * unitVec id s k i = a / speedSum s k := by
      simp only [unitVec, propShare, hi, ↓reduceIte, id_eq, speedSum]
      rw [div_right_comm, div_self (rnd_pos _).ne', ← mul_div_assoc, mul_one]
    exact le_antisymm (sup'_le _ _ (fun i hi => (eu i hi).le))
      ((eu i₀ (hi k).1).symm.le.trans (le_sup' (fun i => a * unitVec id s k i) (hi k).1))
  · intro k
    unfold speedSum
    rw [mul_sum]
    refine sum_le_sum fun i _ => (hload i).trans ?_
    linarith only [mul_le_mul_of_nonneg_right (lt_rnd (s i)).le hT]

private lemma last_work (h : Capacity s p w N cap A T) (hp : ∀ j, 0 < p j) :
    ∑ j, p j ≤ 6*T*cap (numGroups m) := by
  let k := numGroups m
  let S := feasibleSet s k
  have slow (i) (hi : i ∉ S) : load p A i ≤ 2 * groupSpeed s k * T := by
    have hi' : roundSpeed (s i) < groupSpeed s k := by
      simpa [S, feasibleSet] using hi
    exact (h.machine i).trans (mul_le_mul_of_nonneg_right
      ((lt_rnd _).le.trans (mul_le_mul_of_nonneg_left hi'.le (by norm_num))) h.nonneg)
  have hg : (m : ℝ) * groupSpeed s k ≤ 2 * cap k := by
    have hpow : (m : ℝ) ≤ 2 ^ (Nat.log 2 m + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le
    have eq : (2:ℝ)^(Nat.log 2 m + 1) * groupSpeed s k = 2 * groupSpeed s 1 := by
      simp only [groupSpeed, k, numGroups, Nat.add_sub_cancel, Nat.sub_self,
        pow_zero, div_one, pow_succ]
      field_simp
    exact (mul_le_mul_of_nonneg_right hpow (gpos s k).le).trans
      (eq.le.trans (mul_le_mul_of_nonneg_left (h.top k) (by norm_num)))
  have hex : (∑ i ∈ Sᶜ, load p A i) ≤ 4*T*cap k := by
    calc
      _ ≤ ∑ _i ∈ Sᶜ, 2 * groupSpeed s k * T :=
        sum_le_sum (fun i hi => slow i (mem_compl.mp hi))
      _ ≤ (m : ℝ) * (2 * groupSpeed s k * T) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast
          (show (Sᶜ : Finset (Fin m)).card ≤ m by simpa using card_le_univ Sᶜ))
          (mul_nonneg (mul_nonneg (by norm_num) (gpos _ _).le) h.nonneg)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hg h.nonneg]
  have hu := earlier_bound hp A univ n
  simp only [earlier, Fin.isLt, mem_univ, and_self, ↓reduceIte] at hu
  rw [← sum_add_sum_compl S] at hu
  change _ ≤ 6*T*cap k
  have hw : (∑ i ∈ S, load p A i) ≤ 2*T*cap k := h.work k
  linarith only [hu, hw, hex]

private def amount (w : ℝ → ℝ) (N : Finset (Fin m) → (Fin m → ℝ) → ℝ)
    (s : Fin m → ℝ) (p : Fin n → ℝ) (k : ℕ) : ℝ := earlier p (label w N s p) {k} n

private lemma amount_bounds (h : Capacity s p w N cap A T) (hp : ∀ j, 0 < p j)
    (k : ℕ) (hk : k ≤ numGroups m) :
    0 ≤ amount w N s p k ∧ amount w N s p k / cap k ≤ 32*T := by
  have hu : amount w N s p k ≤ ∑ j, p j := by
    unfold amount earlier
    refine sum_le_sum fun j _ => ?_
    split <;> [exact le_rfl; exact (hp _).le]
  refine ⟨by unfold amount earlier; exact sum_nonneg fun j _ => by split <;> [exact (hp _).le; exact le_rfl],
    (div_le_iff₀ (h.pos k)).mpr ?_⟩
  rcases hk.eq_or_lt with e | hk
  · subst k
    exact (hu.trans (last_work h hp)).trans (mul_le_mul_of_nonneg_right
      (by linarith [h.nonneg]) (h.pos _).le)
  · cases n with
    | zero =>
      simp only [Finset.univ_eq_empty, sum_empty] at hu
      exact hu.trans (mul_nonneg (mul_nonneg (by norm_num) h.nonneg) (h.pos _).le)
    | succ t =>
      obtain ⟨_,hl,a,_,_,_,hb⟩ := guess_bound h hp t le_rfl
      obtain ⟨ha,ht⟩ := hb k hk
      exact ht.trans (by linarith only [ha, mul_le_mul_of_nonneg_right hl (h.pos k).le])

private lemma frac_bound (hw : ∀ x, 0 < x → 0 < w x) (hs : ∀ i, 0 < s i) (hp : ∀ j, 0 < p j)
    (i : Fin m) : 0 ≤ fracCompletion s p (levelX w N s p) i ∧
      fracCompletion s p (levelX w N s p) i ≤
        ∑ k ∈ range (numGroups m + 1), amount w N s p k * unitVec w s k i := by
  let d := label w N s p
  have h0 (j : Fin n) : levelX w N s p i j = propShare w s (feasibleSet s (d j)) i := by
    unfold levelX levelFrac
    by_cases hj : j.val = 0
    · rw [if_pos hj, show d j = 1 by simp [d,label,hj]]
      unfold propShare
      split
      · rename_i hi
        let S := feasibleSet s 1
        have he (r) (hr : r ∈ S) : roundSpeed (s r) = groupSpeed s 1 := by
          apply le_antisymm _ (mem_filter.mp hr).2
          simp only [roundSpeed, groupSpeed, topSpeed, Nat.sub_self, pow_zero, div_one]
          exact zpow_le_zpow_right₀ (by norm_num)
            (Int.log_mono_right (hs r) (le_ciSup (Set.finite_range s).bddAbove r))
        have es : (∑ r ∈ S, w (roundSpeed (s r))) = S.card * w (groupSpeed s 1) := by
          rw [← nsmul_eq_mul, ← sum_const]
          exact sum_congr rfl fun r hr => congrArg w (he r hr)
        rw [he i hi, es]
        have hw' := hw _ (gpos s 1)
        have hc : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr (show S.Nonempty from ⟨i,hi⟩)
        change 1 / (S.card : ℝ) = _
        field_simp
      · rfl
    · rw [if_neg hj, show extendSeq p j.val = p j from dif_pos j.isLt]
      simp only [d, label, hj, ↓reduceIte]
  have hnn : 0 ≤ ∑ j, levelX w N s p i j * p j := by
    refine sum_nonneg fun j _ => mul_nonneg ?_ (hp j).le
    rw [h0]
    unfold propShare
    split
    · exact div_nonneg (hw _ (rnd_pos _)).le (sum_nonneg fun r _ => (hw _ (rnd_pos _)).le)
    · exact le_rfl
  refine ⟨div_nonneg hnn (hs i).le, (div_le_div_of_nonneg_left hnn (rnd_pos _) (rnd_le (hs i))).trans_eq ?_⟩
  unfold amount earlier
  simp_rw [sum_mul]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun j _ => ?_
  have hd : d j ∈ range (numGroups m + 1) := by
    rw [mem_range]
    unfold d label
    split
    · unfold numGroups; omega
    · exact Nat.lt_succ_of_le (level_bounds _ _ _).2.1
  rw [sum_eq_single_of_mem (d j) hd, h0]
  · simp only [show label w N s p = d from rfl, j.isLt, mem_singleton, and_self, ↓reduceIte, unitVec]
    ring
  · intro k _ hne
    simp [show label w N s p = d from rfl, Ne.symm hne]

private lemma count_bound (m : ℕ) : ((numGroups m + 1 : ℕ) : ℝ) ≤ 2*(Real.logb 2 m + 1) := by
  have h : (Nat.log 2 m : ℝ) ≤ Real.logb 2 m := by simpa using Real.natLog_le_logb m 2
  unfold numGroups
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 m)]

private lemma fractional_bound (hm : 0 < m) (hs : ∀ i, 0 < s i) (hp : ∀ j, 0 < p j) :
    makespan (fracCompletion s p (alg1X s p)) ≤ 64 * (Real.logb 2 m + 1) * optMakespan s p := by
  obtain ⟨A,h⟩ := infinity_capacity hm hs hp
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  apply ciSup_le
  intro i
  refine (frac_bound (w := id) (N := alg1Norm) (fun _ e => e) hs hp i).2.trans ?_
  calc
    _ ≤ ∑ _k ∈ range (numGroups m + 1), 32 * optMakespan s p := by
      refine sum_le_sum fun k hk => ?_
      obtain ⟨_,ha⟩ := amount_bounds h hp k (Nat.le_of_lt_succ (mem_range.mp hk))
      by_cases hi : i ∈ feasibleSet s k
      · simp only [unitVec, propShare, hi, ↓reduceIte, id_eq]
        rw [div_right_comm, div_self (rnd_pos _).ne', ← mul_div_assoc, mul_one]
        exact ha
      · simp only [unitVec, propShare, hi, ↓reduceIte, zero_div, mul_zero]
        exact mul_nonneg (by norm_num) h.nonneg
    _ ≤ _ := by
      rw [sum_const, card_range, nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_right (count_bound m) h.nonneg]

private lemma feasible (h : Capacity s p w N cap A T) (hm : 0 < m) (hs : ∀ i, 0 < s i)
    (hp : ∀ j, 0 < p j) : SpeedSizeFeasible 8 s p (levelX w N s p) T := by
  intro i j hx
  have claim (k : ℕ) (hk : k ≤ numGroups m) (hi : i ∈ feasibleSet s k)
      (hsize : k ≠ 1 → p j ≤ groupSpeed s k * (8*T)) :
      p j ≤ 8 * s i * T ∧ (⨆ i, s i) / (8 * m) ≤ s i := by
    have hle := ((mem_filter.mp hi).2).trans (rnd_le (hs i))
    constructor
    · by_cases e : k = 1
      · subst k
        have hu := (div_le_iff₀ (gpos s 1)).mp (h.job hp j)
        linarith only [hu, mul_le_mul_of_nonneg_right hle h.nonneg,
          mul_nonneg (hs i).le h.nonneg]
      · linarith only [hsize e, mul_le_mul_of_nonneg_right hle h.nonneg]
    · have hpow : (2 : ℝ)^(k-1) ≤ m := by
        exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2)
          (show k-1 ≤ Nat.log 2 m by unfold numGroups at hk; omega)).trans
            (Nat.pow_log_le_self 2 hm.ne')
      have hu := (div_le_iff₀ (by positivity : (0:ℝ) < 2^(k-1))).mp hle
      rw [div_le_iff₀ (by positivity : (0:ℝ) < 8*m)]
      have ht : (⨆ i, s i) < 2 * topSpeed s := lt_rnd _
      linarith only [hu, ht, mul_le_mul_of_nonneg_left hpow (hs i).le,
        mul_nonneg (hs i).le (Nat.cast_nonneg (α := ℝ) m)]
  unfold levelX levelFrac at hx
  split at hx
  · apply claim 1 (by unfold numGroups; omega) _ (by simp)
    split at hx <;> [assumption; exact (lt_irrefl _ hx).elim]
  · rename_i hj
    let l := levelLam w N s (extendSeq p) j.val
    have hl : l ≤ 8*T := by
      unfold l levelLam
      obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero hj
      rw [ht]
      exact (guess_bound h hp t (by omega)).2.1
    rw [show extendSeq p j.val = p j from dif_pos j.isLt] at hx
    obtain ⟨_, hk,hsz,_⟩ := level_bounds s l (p j)
    apply claim _ hk _ (fun h' => (hsz h').trans (mul_le_mul_of_nonneg_left hl (gpos _ _).le))
    unfold propShare at hx
    split at hx <;> [assumption; exact (lt_irrefl _ hx).elim]

private lemma valid_x (hm : 0 < m) (s : Fin m → ℝ) (p : Fin n → ℝ) : IsFracAlloc (alg1X s p) := by
  obtain ⟨i₀, hi⟩ := fastest hm s
  have single (k : ℕ) (f : Fin m → ℝ) :
      (∀ i, 0 ≤ propShare id f (feasibleSet s k) i) ∧
      ∑ i, propShare id f (feasibleSet s k) i = 1 := by
    let S := feasibleSet s k
    have hsum : 0 < ∑ i ∈ S, roundSpeed (f i) := sum_pos (fun i _ => rnd_pos _) ⟨i₀,(hi k).1⟩
    constructor
    · intro i
      unfold propShare
      split <;> [exact div_nonneg (rnd_pos _).le hsum.le; exact le_rfl]
    · simp only [propShare, id_eq, ← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_div]
      exact div_self hsum.ne'
  have job (j) : (∀ i, 0 ≤ alg1X s p i j) ∧ ∑ i, alg1X s p i j = 1 := by
    unfold alg1X levelX levelFrac
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceIte]
      have hcard : 0 < ((feasibleSet s 1).card : ℝ) := by
        exact_mod_cast card_pos.mpr (show (feasibleSet s 1).Nonempty from ⟨i₀,(hi 1).1⟩)
      constructor
      · intro i; split <;> positivity
      · rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
        field_simp
    · simp only [hj, ↓reduceIte]
      exact single _ s
  exact ⟨fun i j => (job j).1 i, fun j => (job j).2⟩

private lemma short_exp {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) : Real.exp x ≤ 1 + 2*x := by
  refine (Real.exp_bound_div_one_sub_of_interval hx (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 1-x)]
  nlinarith

private lemma moment {x : Fin m → Fin n → ℝ} {B : ℝ} (hB : 0 < B)
    (hs : ∀ i, 0 < s i) (hp : ∀ j, 0 < p j) (hx : IsFracAlloc x)
    (i : Fin m) (hsmall : ∀ j, 0 < x i j → p j / s i / B ≤ 1/2) :
    (∑ ω, roundProb x ω * Real.exp (completion s p ω i / B)) ≤
      Real.exp (2 * fracCompletion s p x i / B) := by
  let t := fun j => p j / s i / B
  let g := fun j r => x r j * Real.exp (if r = i then t j else 0)
  have prod_eq (ω : Fin n → Fin m) : roundProb x ω * Real.exp (completion s p ω i / B) =
      ∏ j, g j (ω j) := by
    unfold roundProb completion load g t
    rw [sum_div, sum_div, sum_filter, Real.exp_sum, prod_mul_distrib]
  simp_rw [prod_eq]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Fin m) g]
  have factor (j) : (∑ r, g j r) ≤ Real.exp (2 * x i j * t j) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    have hsum : (∑ r, g j r) = ∑ r, (x r j + if r = i then x i j * (Real.exp (t j) - 1) else 0) := by
      refine sum_congr rfl fun r _ => ?_
      by_cases hr : r = i
      · subst r; simp [g]; ring
      · simp [g, hr]
    rw [hsum, sum_add_distrib, hx.2 j, sum_ite_eq', if_pos (mem_univ i)]
    rcases (hx.1 i j).eq_or_lt with hz | hz
    · simp [← hz]
    · have ht : 0 ≤ t j := div_nonneg (div_nonneg (hp _).le (hs _).le) hB.le
      linarith only [mul_le_mul_of_nonneg_left (short_exp ht (hsmall j hz)) hz.le]
  refine (prod_le_prod (fun j _ => sum_nonneg fun r _ =>
    mul_nonneg (hx.1 r j) (Real.exp_pos _).le) (fun j _ => factor j)).trans_eq ?_
  rw [← Real.exp_sum]
  congr 1
  unfold fracCompletion t
  rw [sum_div, mul_sum, sum_div]
  exact sum_congr rfl fun j _ => by ring

private lemma log_scale (hm : 0 < m) :
    1 ≤ Real.logb 2 m + 1 ∧ (m:ℝ) * Real.exp (-3*(Real.logb 2 m + 1)) ≤ 1 / (m:ℝ)^2 := by
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h0 : (0:ℝ) < m := by positivity
  have hlog : Real.log m ≤ Real.logb 2 m := by
    rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
    exact mul_le_of_le_one_right (Real.log_nonneg h1)
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
  refine ⟨by linarith [Real.log_nonneg h1], ?_⟩
  calc
    _ ≤ (m:ℝ) * Real.exp (-(3 * Real.log m)) := by
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) h0.le
    _ = _ := by
      rw [Real.exp_neg, show (3:ℝ) = (↑(3:ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log h0]
      field_simp

private lemma shifted {x : Fin m → Fin n → ℝ} (hm : 0 < m) (hs : ∀ i, 0 < s i)
    (hp : ∀ j, 0 < p j) (hx : IsFracAlloc x) (hT : 0 < T) (hf : SpeedSizeFeasible 8 s p x T)
    (hc : makespan (fracCompletion s p x) ≤ 64 * (Real.logb 2 m + 1) * T) :
    (∑ ω, roundProb x ω * Real.exp (makespan (completion s p ω) / (16*T) -
      11*(Real.logb 2 m + 1))) ≤ 1/(m:ℝ)^2 := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let L := Real.logb 2 m + 1
  let B := 16*T
  have hB : 0 < B := by unfold B; positivity
  have hω (ω) : 0 ≤ roundProb x ω := prod_nonneg fun j _ => hx.1 _ _
  calc
    _ ≤ ∑ ω, ∑ i, roundProb x ω * Real.exp (completion s p ω i / B - 11*L) := by
      refine sum_le_sum fun ω _ => ?_
      obtain ⟨i,hi⟩ := exists_eq_ciSup_of_finite (f := completion s p ω)
      unfold makespan
      rw [← hi]
      exact single_le_sum (f := fun r => roundProb x ω * Real.exp (completion s p ω r / B - 11*L))
        (fun r _ => mul_nonneg (hω ω) (Real.exp_pos _).le) (mem_univ i)
    _ ≤ ∑ _i : Fin m, Real.exp (-3*L) := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      have hj (j) (hij : 0 < x i j) : p j / s i / B ≤ 1/2 := by
        rw [div_le_iff₀ hB, div_le_iff₀ (hs i)]
        unfold B
        linarith only [(hf i j hij).1]
      have hc' : fracCompletion s p x i ≤ 64 * L * T :=
        (le_ciSup (Set.finite_range (fracCompletion s p x)).bddAbove i).trans hc
      simp_rw [Real.exp_sub, ← mul_div_assoc]
      rw [← sum_div]
      refine (div_le_div_of_nonneg_right (moment hB hs hp hx i hj) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_sub, Real.exp_le_exp, sub_le_iff_le_add, div_le_iff₀ hB]
      unfold B
      linarith only [hc']
    _ ≤ _ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact (log_scale hm).2

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ), 0 < m → ∀ (s : Fin m → ℝ) (p : Fin n → ℝ),
      (∀ i, 0 < s i) → (∀ j, 0 < p j) →
        1 - 1 / (m : ℝ) ^ 2 ≤
            roundProbEvent (alg1X s p) (fun ω => makespan (completion s p ω) ≤
              C * (Real.logb 2 m + 1) * optMakespan s p) ∧
          roundExpect (alg1X s p) (fun ω => makespan (completion s p ω)) ≤
            C * (Real.logb 2 m + 1) * optMakespan s p := by
  classical
  refine ⟨192, by norm_num, ?_⟩
  intro m n hm s p hs hp
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨A,h⟩ := infinity_capacity hm hs hp
  let x := alg1X s p
  let T := optMakespan s p
  let L := Real.logb 2 m + 1
  let R := fun ω => makespan (completion s p ω)
  let P := roundProb x
  have hx : IsFracAlloc x := valid_x hm s p
  have hP (ω) : 0 ≤ P ω := prod_nonneg fun j _ => hx.1 _ _
  have total : ∑ ω, P ω = 1 := by
    unfold P roundProb
    rw [← Fintype.prod_sum (κ := fun _ : Fin n => Fin m) (fun j i => x i j)]
    simp [hx.2]
  have hL : 1 ≤ L := (log_scale hm).1
  have hsmall : 1 / (m:ℝ)^2 ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (one_le_pow₀ (by exact_mod_cast hm : (1:ℝ) ≤ m)) |>.trans_eq (by norm_num)
  rcases (h.nonneg).eq_or_lt with he | hT
  · have hempty : IsEmpty (Fin n) := ⟨fun j => by
      have hp' := h.each hp j
      rw [← he, mul_zero] at hp'
      exact (hp j).not_ge hp'⟩
    have zr (ω : Fin n → Fin m) : makespan (completion s p ω) = 0 := by
      simp [makespan, completion, load]
    simp only [roundProbEvent, roundExpect, zr, ← he, mul_zero, le_refl, filter_true,
      show ∑ ω, roundProb (alg1X s p) ω = 1 from total, sum_const_zero, and_true]
    exact sub_le_self _ (by positivity)
  have hb : makespan (fracCompletion s p x) ≤ 64 * L * T :=
    fractional_bound hm hs hp
  have hf : SpeedSizeFeasible 8 s p x T := feasible h hm hs hp
  let Z := fun ω => Real.exp (R ω / (16*T) - 11*L)
  have hz : ∑ ω, P ω * Z ω ≤ 1/(m:ℝ)^2 := shifted hm hs hp hx hT hf hb
  have ht : 0 < T := hT
  have ht' : 0 < 16*T := by positivity
  constructor
  · unfold roundProbEvent
    rw [sum_filter, sub_le_iff_le_add]
    calc
      _ = ∑ ω, P ω := total.symm
      _ ≤ ∑ ω, ((if R ω ≤ 192*L*T then P ω else 0) + P ω * Z ω) := by
        refine sum_le_sum fun ω _ => ?_
        split
        · exact le_add_of_nonneg_right (mul_nonneg (hP ω) (Real.exp_pos _).le)
        · rename_i bad
          rw [zero_add]
          refine le_mul_of_one_le_right (hP ω) (Real.one_le_exp_iff.mpr ?_)
          rw [sub_nonneg, le_div_iff₀ ht']
          linarith only [bad, mul_le_mul_of_nonneg_right hL ht.le, ht]
      _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add le_rfl hz
  · change ∑ ω, P ω * R ω ≤ 192*L*T
    calc
      _ ≤ ∑ ω, (P ω * (176*L*T) + P ω * Z ω * (16*T)) := by
        refine sum_le_sum fun ω _ => ?_
        rw [mul_assoc (P ω) (Z ω), ← mul_add]
        apply mul_le_mul_of_nonneg_left _ (hP ω)
        have hu : R ω / (16*T) ≤ Z ω + 11*L := by
          unfold Z
          linarith only [Real.add_one_le_exp (R ω / (16*T) - 11*L)]
        linarith only [(div_le_iff₀ ht').mp hu]
      _ ≤ _ := by
        rw [sum_add_distrib, ← sum_mul, ← sum_mul, total]
        linarith only [mul_le_mul_of_nonneg_right (hz.trans hsmall) ht'.le,
          mul_le_mul_of_nonneg_right hL ht.le]

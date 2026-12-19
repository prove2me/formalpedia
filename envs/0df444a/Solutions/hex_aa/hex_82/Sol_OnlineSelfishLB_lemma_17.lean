-- Prove2me | solution 1 for OnlineSelfishLB.lemma_17
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:33:15.496481+00:00
-- url     : https://prove2.me/submissions/7eceaa47-e0b6-41ef-b40a-ca90303d78eb

import Mathlib
import Definitions.hex_dc.hex_8a.Def_OnlineSelfishLB_LevelAlg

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

private def qCap (q : ℝ) (s : Fin m → ℝ) (k : ℕ) : ℝ :=
  (∑ i ∈ feasibleSet s k, alg3Weight q (roundSpeed (s i))) ^ (1 / (q / (q-1)))

private lemma root_pow {x q : ℝ} (hx : 0 ≤ x) (hq : 0 < q) : (x ^ q) ^ (1/q) = x := by
  rw [← Real.rpow_mul hx, mul_one_div_cancel hq.ne', Real.rpow_one]

private lemma lp_capacity {q : ℝ} (hq : 1 < q) (hm : 0 < m)
    (hs : ∀ i, 0 < s i) (hp : ∀ j, 0 < p j) :
    ∃ A, Capacity s p (alg3Weight q) (alg3Norm q) (qCap q s) A (optLq q s p) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨A,hA⟩ := exists_eq_ciInf_of_finite (f := fun A => lqNorm q (completion s p A))
  change lqNorm q (completion s p A) = optLq q s p at hA
  let d := q / (q - 1)
  have hq0 : 0 < q := by linarith
  have hd : 0 < d := div_pos hq0 (by linarith)
  have conj : Real.HolderConjugate q d := (Real.holderConjugate_iff_eq_conjExponent hq).mpr rfl
  let v := fun i => roundSpeed (s i)
  have hv (i) : 0 < v i := rnd_pos _
  have hC (i) : 0 ≤ completion s p A i :=
    div_nonneg (sum_nonneg fun j _ => (hp j).le) (hs i).le
  have hT : 0 ≤ optLq q s p := by
    rw [← hA]; unfold lqNorm; positivity
  obtain ⟨i₀,hi⟩ := fastest hm s
  have top (k) : groupSpeed s 1 ≤ qCap q s k := by
    have hu : v i₀ ^ d ≤ ∑ i ∈ feasibleSet s k, v i ^ d :=
      single_le_sum (f := fun i => v i ^ d)
        (fun i _ => Real.rpow_nonneg (hv i).le _) (hi k).1
    rw [← (hi k).2]
    exact (root_pow (hv i₀).le hd).symm.le.trans
      (Real.rpow_le_rpow (by have := hv i₀; positivity) hu (by positivity))
  refine ⟨A,hT,?_,top,?_,?_⟩
  · intro i
    have hu : |completion s p A i| ^ q ≤ ∑ r, |completion s p A r| ^ q :=
      single_le_sum (f := fun r => |completion s p A r| ^ q)
        (fun r _ => by positivity) (mem_univ i)
    have hle : completion s p A i ≤ optLq q s p := by
      rw [← hA, ← abs_of_nonneg (hC i)]
      exact (root_pow (abs_nonneg _) hq0).symm.le.trans
        (Real.rpow_le_rpow (by positivity) hu (by positivity))
    rw [mul_comm]
    exact (div_le_iff₀ (hs _)).mp hle
  · intro k a ha
    let S := feasibleSet s k
    let U := ∑ i ∈ S, v i ^ d
    have hU : 0 < U := sum_pos (fun i _ => Real.rpow_pos_of_pos (hv i) _) ⟨i₀, (hi k).1⟩
    have hdq : (d-1)*q = d := by
      unfold d; have : q - 1 ≠ 0 := by linarith
      field_simp; ring
    have eq : ∑ i ∈ S, |a * unitVec (alg3Weight q) s k i| ^ q = (a/U)^q * U := by
      conv_rhs => arg 2; unfold U
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hvec : a * unitVec (alg3Weight q) s k i = a/U * v i ^ (d-1) := by
        simp only [unitVec, propShare, show i ∈ feasibleSet s k from hi, ↓reduceIte]
        change a * (v i ^ d / U / v i) = _
        rw [Real.rpow_sub_one (hv i).ne']
        ring
      rw [hvec, abs_of_nonneg (mul_nonneg (div_nonneg ha hU.le)
        (Real.rpow_nonneg (hv i).le _)), Real.mul_rpow (div_nonneg ha hU.le)
        (Real.rpow_nonneg (hv i).le _), ← Real.rpow_mul (hv i).le, hdq]
    have hinv : 1/q + 1/d = 1 := by
      simpa [one_div] using (Real.holderConjugate_iff.mp conj).2
    change (∑ i ∈ S, |a * unitVec (alg3Weight q) s k i| ^ q) ^ (1/q) = a / U ^ (1/d)
    rw [eq, Real.mul_rpow (Real.rpow_nonneg (div_nonneg ha hU.le) _) hU.le,
      root_pow (div_nonneg ha hU.le) hq0, eq_div_iff (by positivity : U ^ (1/d) ≠ 0),
      mul_assoc, ← Real.rpow_add hU, hinv, Real.rpow_one, div_mul_cancel₀ a hU.ne']
  · intro k
    let S := feasibleSet s k
    let C := completion s p A
    have hold := Real.inner_le_Lp_mul_Lq_of_nonneg S (f := C) (g := v) conj
      (fun i _ => hC i) (fun i _ => (hv i).le)
    have le : (∑ i ∈ S, C i ^ q) ^ (1/q) ≤ optLq q s p := by
      rw [← hA]; unfold lqNorm
      refine Real.rpow_le_rpow (sum_nonneg fun i _ => Real.rpow_nonneg (hC i) _) ?_ (by positivity)
      exact (sum_le_sum (s := S) (g := fun i => |C i| ^ q) (fun i _ => by
        rw [abs_of_nonneg (show 0 ≤ C i from hC i)])).trans
          (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => by positivity))
    calc
      _ ≤ 2 * ∑ i ∈ S, C i * v i := by
        rw [mul_sum]
        refine sum_le_sum fun i _ => ?_
        have e : C i * s i = load p A i := div_mul_cancel₀ _ (hs i).ne'
        have hi : s i ≤ 2 * v i := (lt_rnd _).le
        linarith only [e, mul_le_mul_of_nonneg_left hi (show 0 ≤ C i from hC i)]
      _ ≤ 2 * (optLq q s p * qCap q s k) := by
        exact mul_le_mul_of_nonneg_left (hold.trans
          (mul_le_mul_of_nonneg_right le ((gpos s 1).le.trans (top k)))) (by norm_num)
      _ = _ := by ring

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

private lemma lp_sum_bound {q : ℝ} (hq : 1 < q) (v : ℕ → Fin m → ℝ) (S : Finset ℕ) :
    lqNorm q (fun i => ∑ k ∈ S, v k i) ≤ ∑ k ∈ S, lqNorm q (v k) := by
  have hq0 : 0 < q := by linarith
  induction S using Finset.induction_on with
  | empty => simp [lqNorm, Real.zero_rpow hq0.ne', Real.zero_rpow (inv_ne_zero hq0.ne')]
  | @insert k S hk ih =>
    simp only [sum_insert hk]
    exact (Real.Lp_add_le univ (v k) (fun i => ∑ r ∈ S, v r i) hq.le).trans
      (add_le_add le_rfl ih)

theorem solution :
    ∀ q : ℝ, 1 < q → ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ), 0 < m →
      ∀ (s : Fin m → ℝ) (p : Fin n → ℝ), (∀ i, 0 < s i) → (∀ j, 0 < p j) →
        lqNorm q (fracCompletion s p (alg3X q s p)) ≤
          C * (Real.logb 2 m + 1) * optLq q s p := by
  intro q hq
  refine ⟨64, by norm_num, ?_⟩
  intro m n hm s p hs hp
  obtain ⟨A,h⟩ := lp_capacity hq hm hs hp
  let v := fun k i => amount (alg3Weight q) (alg3Norm q) s p k * unitVec (alg3Weight q) s k i
  let S := range (numGroups m + 1)
  have hq0 : 0 < q := by linarith
  have hw : ∀ x, 0 < x → 0 < alg3Weight q x := fun x hx => Real.rpow_pos_of_pos hx _
  calc
    _ ≤ lqNorm q (fun i => ∑ k ∈ S, v k i) := by
      unfold lqNorm
      refine Real.rpow_le_rpow (by positivity) (sum_le_sum fun i _ => ?_) (by positivity)
      have hf := frac_bound (N := alg3Norm q) hw hs hp i
      exact Real.rpow_le_rpow (abs_nonneg _) ((abs_of_nonneg hf.1).le.trans
        (hf.2.trans (le_abs_self _))) hq0.le
    _ ≤ ∑ k ∈ S, lqNorm q (v k) := lp_sum_bound hq v S
    _ ≤ ∑ _k ∈ S, 32 * optLq q s p := by
      refine sum_le_sum fun k hk => ?_
      obtain ⟨hn,ha⟩ := amount_bounds h hp k (Nat.le_of_lt_succ (mem_range.mp hk))
      have eq : lqNorm q (v k) = alg3Norm q (feasibleSet s k) (v k) := by
        unfold lqNorm alg3Norm
        congr 1
        symm
        refine sum_subset (subset_univ _) fun i _ hi => ?_
        simp [v, unitVec, propShare, hi, Real.zero_rpow hq0.ne']
      exact eq.le.trans ((h.norm k _ hn).le.trans ha)
    _ ≤ _ := by
      unfold S
      rw [sum_const, card_range, nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_right (count_bound m) h.nonneg]

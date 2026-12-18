-- Prove2me | solution 1 for SmallBufferQueues.idle_server_queue_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:58:44.61667+00:00
-- url     : https://prove2.me/submissions/19c5c380-a1f0-4ea2-b11a-d89feafdf9d8

import Definitions.hex_4e.hex_dc.Def_SmallBufferQueues_goodPeriod

open SmallBufferQueues Classical

private theorem open_reward {n m : ℕ} {S : System n m} {x : State n m} {ξ : Noise n m}
    {a : Fin n → Fin m} {j : Fin m} (h : ¬busy S x ξ a j) {i : Fin n} (hi : sends S x ξ i) :
    wouldAccept S x ξ a i j := by
  classical
  have hb : x.buf j = false := by cases he : x.buf j <;> simp_all [busy]
  refine ⟨hi,hb,fun l _ hl haj => False.elim (h (Or.inr ?_))⟩
  let K := Finset.univ.filter fun v => sends S x ξ v ∧ a v = j
  have hlK : l ∈ K := by simp [K,hl,haj]
  obtain ⟨v,hv,hmin⟩ := K.exists_min_image (ξ.prioU j) ⟨l,hlK⟩
  let M := K.filter fun w => ξ.prioU j v = ξ.prioU j w
  have hvM : v ∈ M := by simp [M,hv]
  obtain ⟨w,hw,hwmin⟩ := M.exists_min_image id ⟨v,hvM⟩
  have ⟨hwK,hvw⟩ := Finset.mem_filter.mp hw
  obtain ⟨hsw,haw⟩ : sends S x ξ w ∧ a w = j := by simpa [K] using hwK
  refine ⟨w,?_,haw⟩
  unfold accepted
  rw [haw]
  refine ⟨hsw,hb,fun u hne hsu hau => ?_⟩
  have huK : u ∈ K := by simp [K,hsu,hau]
  have hle := hmin u huK
  rw [hvw] at hle
  rcases lt_or_eq_of_le hle with hlt | he
  · exact Or.inl hlt
  · exact Or.inr ⟨he,lt_of_le_of_ne (hwmin u (Finset.mem_filter.mpr ⟨huK,hvw.trans he⟩)) hne.symm⟩

private def count (P : ℕ → Prop) [DecidablePred P] (v : ℕ) : ℝ :=
  ∑ u ∈ Finset.range v, if P u then 1 else 0

private theorem count_card (P : ℕ → Prop) [DecidablePred P] (v : ℕ) :
    count P v = ((Finset.range v).filter P).card := by simp [count]

theorem solution {n m : ℕ} (S : System n m) (π : Policy n m) (x : State n m)
    (ω : ℕ → Noise n m) (s T : ℕ) (δ : ℝ) (hg : goodPeriod S π x s T δ ω)
    (j : Fin m) (ho : ((Finset.range T).filter fun u =>
      busy S (traj S π x ω (s+u)) (ω (s+u)) (choices S π ω (s+u)) j).card < (T : ℝ)/2)
    (i : Fin n) :
    ((traj S π x ω (s+T)).queue i : ℝ) ≤ max
      (((traj S π x ω s).queue i : ℝ) - (1/2-S.lam i-2*δ)*T)
      ((S.lam i/2+2*δ)*T) := by
  let st := fun u => traj S π x ω (s+u)
  let z := fun u => ω (s+u)
  let a := fun u => choices S π ω (s+u)
  let q := fun u => ((st u).queue i : ℝ)
  let A := fun u => arrives S (z u) i
  let D := fun u => accepted S (st u) (z u) (a u) i
  let I := fun u => ¬sends S (st u) (z u) i
  let W := fun u => wouldAccept S (st u) (z u) (a u) i j
  let B := fun u => busy S (st u) (z u) (a u) j
  change q T ≤ max (q 0 - _) _
  have one (u : ℕ) : q (u+1) + (if D u then 1 else 0) = q u + (if A u then 1 else 0) := by
    have h : (st (u+1)).queue i + (if D u then 1 else 0) = (st u).queue i + (if A u then 1 else 0) := by
      change afterArrival S (st u) (z u) i - (if D u then 1 else 0) + (if D u then 1 else 0) = afterArrival S (st u) (z u) i
      by_cases hd : D u
      · have hp : 0 < afterArrival S (st u) (z u) i := hd.1
        simp only [if_pos hd]; omega
      · simp [hd]
    dsimp only [q]
    exact_mod_cast h
  have balance v : q v + count D v = q 0 + count A v := by
    induction v with
    | zero => simp [count]
    | succ u ih =>
      change q (u+1) + (∑ u ∈ Finset.range (u+1), _) = _
      simp only [count,Finset.sum_range_succ] at *
      linarith [one u]
  have hA (v l : ℕ) (h : v+l = T) : count A T - count A v ≤ S.lam i*l+δ*T := by
    have ha := hg.1 i v l h.le
    rw [← count_card] at ha
    have hadd : count A T = count A v + count (fun u => arrives S (ω (s+v+u)) i) l := by
      rw [← h]
      unfold count
      rw [Finset.sum_range_add (n := v) (m := l)]
      simp only [A,z,Nat.add_assoc]
    linarith
  have hD : (T:ℝ)/2 - count I T - δ*T ≤ count D T := by
    have hr := hg.2.2 i
    unfold regret at hr
    have hs := Finset.le_sup (f := fun l : Fin m =>
      ((Finset.range T).filter fun u => wouldAccept S (st u) (z u) (a u) i l).card) (Finset.mem_univ j)
    have hs' : count W T ≤ ((Finset.univ.sup fun l : Fin m => ((Finset.range T).filter fun u => wouldAccept S (st u) (z u) (a u) i l).card : ℕ) : ℝ) := by rw [count_card]; exact_mod_cast hs
    have hp u : (1 : ℝ) ≤ (if W u then 1 else 0) + (if I u then 1 else 0) + (if B u then 1 else 0) := by
      by_cases hi : I u <;> by_cases hb : B u <;> by_cases hw : W u <;> simp [hi,hb,hw]
      exact (hw (open_reward hb (Classical.not_not.mp hi))).elim
    have he := Finset.sum_le_sum (s := Finset.range T) fun u _ => hp u
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at he
    change (T:ℝ) ≤ count W T + count I T + count B T at he
    rw [count_card (v := T) (P := B)] at he
    dsimp only [W,st,z,a,B] at *
    rw [count_card D T]
    dsimp only [D,st,z,a] at *
    linarith
  let E := (Finset.range T).filter I
  by_cases hE : E.Nonempty
  · let u := E.max' hE
    have hu := E.max'_mem hE
    have ⟨huT,huI⟩ := Finset.mem_filter.mp hu
    have hut : u < T := Finset.mem_range.mp huT
    have hzero : q (u+1) = 0 := by
      have hh : afterArrival S (st u) (z u) i = 0 := Nat.eq_zero_of_not_pos huI
      change ((afterArrival S (st u) (z u) i - _ : ℕ) : ℝ) = 0
      simp [hh]
    let v := u+1
    let l := T-v
    have hsplit : v+l=T := by dsimp [v,l]; omega
    have hIa : count I T = count I v := by
      rw [← hsplit]; unfold count
      rw [Finset.sum_range_add]
      suffices (∑ w ∈ Finset.range l, (if I (v+w) then 1 else 0 : ℝ)) = 0 by linarith
      apply Finset.sum_eq_zero
      intro w hw
      suffices ¬ I (v+w) by simp [this]
      intro hi
      have hw' := Finset.mem_range.mp hw
      have hmem : v+w ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hi⟩
      have := E.le_max' _ hmem
      change v+w ≤ u at this
      dsimp [v] at this; omega
    have hiD : count I v + count D v ≤ v := by
      have hp w : (if I w then 1 else 0 : ℝ) + (if D w then 1 else 0) ≤ 1 := by
        by_cases hd : D w
        · have hi : ¬ I w := fun h => h hd.1
          simp [hd,hi]
        · split <;> simp [hd]
      simpa [count,Finset.sum_add_distrib] using Finset.sum_le_sum (s := Finset.range v) fun w _ => hp w
    have hdmono : count D v ≤ count D T := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      intro w _ _; split <;> norm_num
    have hv := balance v
    have ht := balance T
    have hh := hA v l hsplit
    change q v = 0 at hzero
    have hs : (v:ℝ)+l=T := by exact_mod_cast hsplit
    have hδ : 0 ≤ δ*T := by simpa using hg.1 i 0 0 (by omega)
    apply le_max_of_le_right
    by_cases hl : (l:ℝ) ≤ T/2
    · nlinarith [mul_le_mul_of_nonneg_left hl (S.lam_nonneg i)]
    · have hnon := S.lam_le_one i
      nlinarith [mul_nonneg (sub_nonneg.mpr hnon) (show 0 ≤ (l:ℝ)-T/2 by linarith)]
  · have hz : count I T = 0 := by rw [count_card]; change (E.card:ℝ) = 0; simp [Finset.not_nonempty_iff_eq_empty.mp hE]
    have := hA 0 T (by omega)
    rw [show count A 0 = 0 by simp [count], sub_zero] at this
    have ht := balance T
    apply le_max_of_le_left
    change count A T ≤ _ at this
    linarith

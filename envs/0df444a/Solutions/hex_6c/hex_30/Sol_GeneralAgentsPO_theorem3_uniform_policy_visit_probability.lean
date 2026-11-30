-- Prove2me | solution 1 for GeneralAgentsPO.theorem3_uniform_policy_visit_probability
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T22:52:16.242084+00:00
-- url     : https://prove2.me/submissions/b16b8872-5782-4f48-a84b-d946614b9345

import Mathlib
import Definitions.hex_d1.hex_8c.Def_GeneralAgentsPO_Basic

open GeneralAgentsWorldModels

namespace GeneralAgentsPO

theorem _root_.solution {S A O : Type*} [Fintype S] [DecidableEq S]
    [Fintype A] [DecidableEq A] [Fintype O] (M : POCMP S A O) (hM : M.toCMP.IsCommunicating)
    (π : StochPolicy O A) (hπ : ∀ h o c, π.act h o c = 1 / Fintype.card A)
    (s s' : S) (a : A) (n : ℕ) (w : Fin n → Bool) (s₀ : S) :
    obsGoalProb M π [visitSeq s a s' (List.ofFn w)] s₀ =
      M.P s a s' ^ onesCount w * (1 - M.P s a s') ^ (n - onesCount w) := by
  classical
  letI : Nonempty A := ⟨a⟩
  let μ : StochPolicy S A := {
    act := fun _ _ _ => 1 / Fintype.card A
    nonneg := by intros; positivity
    sum_one := by intros; simp [Fintype.card_ne_zero] }
  have cylinder (T : ℕ) (u : Fin T → S × A) :
      obsPrefixProb M π s₀ u = prefixProb M.toCMP μ s₀ u := by
    unfold obsPrefixProb prefixProb
    congr 1
    simp only [hπ]
    let f (i : Fin T) := (1 / (Fintype.card A : ℝ)) *
      (if h : i.val + 1 < T then M.P (u i).1 (u i).2 (u ⟨i.val+1,h⟩).1 else 1)
    change (∑ o : Fin T → O, ∏ i, _ ) = ∏ i, f i
    simp only [mul_assoc]
    change (∑ o : Fin T → O, ∏ i, M.obs (u i).1 (o i) * f i) = _
    simp_rw [Finset.prod_mul_distrib]
    rw [← Finset.sum_mul]
    have hs := Finset.prod_univ_sum (fun _ : Fin T => (Finset.univ : Finset O))
      (fun i o => M.obs (u i).1 o)
    simpa [M.obs_sum_one] using congrArg (fun z : ℝ => z * ∏ i, f i) hs.symm
  have reduction (ψ : CompGoal S A) :
      obsGoalProb M π ψ s₀ = goalProb M.toCMP μ ψ s₀ := by
    simp [obsGoalProb, goalProb, obsProbUpTo, probUpTo, cylinder]
  rw [reduction]
  have fully (M : CMP S A) (hM : M.IsCommunicating) :
      goalProb M μ [visitSeq s a s' (List.ofFn w)] s₀ =
        M.P s a s' ^ onesCount w * (1 - M.P s a s') ^ (n - onesCount w) := by
    let K (f : S → ℝ) (x : S) :=
      (∑ c : A, ∑ y : S, M.P x c y *
        (if (x,c) = (s,a) then 0 else f y)) / Fintype.card A
    have Kfixed (f : S → ℝ) (hf : ∀ x, 0 ≤ f x) (he : ∀ x, K f x = f x) :
        ∀ x, f x = 0 := by
      obtain ⟨z, _, hz⟩ := Finset.exists_max_image Finset.univ f ⟨s, Finset.mem_univ _⟩
      have mx (x : S) := hz x (Finset.mem_univ x)
      have deficit (x : S) (hx : f x = f z) (c : A) (y : S) :
          M.P x c y * (f z - (if (x,c) = (s,a) then 0 else f y)) = 0 := by
        let d (c : A) (y : S) := M.P x c y * (f z - (if (x,c) = (s,a) then 0 else f y))
        have pos (c : A) (y : S) : 0 ≤ d c y := by
          apply mul_nonneg (M.nonneg ..) (sub_nonneg.mpr ?_)
          split <;> first | exact hf _ | exact mx _
        have hsum : (∑ c : A, ∑ y : S, d c y) = 0 := by
          simp only [d, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, M.sum_one, one_mul,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have h := he x
          change _ / (Fintype.card A : ℝ) = f x at h
          have hh := (div_eq_iff (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card A : ℝ) ≠ 0)).mp h
          rw [hx] at hh
          linarith
        exact le_antisymm ((Finset.single_le_sum (fun i _ => pos c i) (Finset.mem_univ y)).trans
          ((Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun j _ => pos i j))
            (Finset.mem_univ c)).trans hsum.le)) (pos c y)
      have atS : f s = f z := by
        by_cases h : z = s
        · rw [h]
        have path := hM z s h
        have propagate (x y : S) (edge : ∃ c, 0 < M.P x c y) (hx : f x = f z) : f y = f z := by
          obtain ⟨c,hc⟩ := edge
          have hh := (mul_eq_zero.mp (deficit x hx c y)).resolve_left hc.ne'
          split at hh
          · linarith [hf y, mx y]
          · linarith
        have along (y : S) (hp : Relation.TransGen (fun x y => ∃ c, 0 < M.P x c y) z y) : f y = f z := by
          induction hp with
          | single edge => exact propagate _ _ edge rfl
          | tail _ edge ih => exact propagate _ _ edge ih
        exact along s path
      have row := M.sum_one s a
      by_contra! h
      obtain ⟨x,hx⟩ := h
      have hp : 0 < f z := lt_of_lt_of_le (lt_of_le_of_ne (hf x) (Ne.symm hx)) (mx x)
      have zero (y : S) : M.P s a y = 0 := by
        simpa [hp.ne'] using deficit s atS a y
      simp [zero] at row
    let cut {n m : ℕ} (hm : n ≤ m) (v : Fin m → S × A) (i : Fin n) := v (Fin.castLE hm i)
    have step (π : StochPolicy S A) (s : S) (n : ℕ) (v : Fin (n+1) → S × A) :
        prefixProb M π s v = prefixProb M π s (cut n.le_succ v) *
          ((if hn : 0 < n then M.P (v ⟨n-1,by omega⟩).1 (v ⟨n-1,by omega⟩).2
              (v (Fin.last n)).1 else if (v (Fin.last n)).1 = s then 1 else 0) *
            π.act (List.ofFn (cut n.le_succ v)) (v (Fin.last n)).1 (v (Fin.last n)).2) := by
      cases n with
      | zero =>
        simp [prefixProb, histBefore, Fin.last_zero, cut, Fin.prod_univ_one, mul_comm]
      | succ k =>
        let w := cut (Nat.le_succ (k+1)) v
        have transEq :
            (∏ i : Fin (k+1), M.P (v i.castSucc).1 (v i.castSucc).2 (v ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩).1) =
            (∏ i : Fin (k+1), if hi : i.val+1 < k+1 then
              M.P (w i).1 (w i).2 (w ⟨i.val+1,hi⟩).1 else 1) *
              M.P (v ⟨k,by omega⟩).1 (v ⟨k,by omega⟩).2 (v (Fin.last (k+1))).1 := by
          rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc (fun i : Fin (k+1) =>
            if hi : i.val+1 < k+1 then M.P (w i).1 (w i).2 (w ⟨i.val+1,hi⟩).1 else 1)]
          simp only [Fin.val_last, lt_irrefl, dite_false, mul_one]
          congr 1
          apply Finset.prod_congr rfl
          intro i _
          rw [dif_pos (show i.castSucc.val+1 < k+1 by have := i.isLt; exact Nat.succ_lt_succ this)]
          rfl
        unfold prefixProb
        simp only [Finset.prod_mul_distrib]
        rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc (fun i : Fin (k+1+1) =>
          if hi : i.val+1 < k+1+1 then M.P (v i).1 (v i).2 (v ⟨i.val+1, hi⟩).1 else 1)]
        simp only [Fin.val_last, lt_irrefl, dite_false, mul_one, Fin.val_castSucc,
          Nat.succ_lt_succ_iff, Fin.is_lt, dite_true, Nat.zero_lt_succ, Nat.add_one_sub_one]
        simp only [Nat.succ_lt_succ_iff] at transEq
        rw [transEq]
        simp only [cut, w, histBefore, Fin.castLE, Fin.castSucc, Fin.cast]
        ac_rfl
    have mass (π : StochPolicy S A) (s : S) {n : ℕ} (u : Fin n → S × A) :
        (∑ x : S × A, prefixProb M π s (Fin.snoc u x)) = prefixProb M π s u := by
      have rest (x : S × A) : cut n.le_succ (Fin.snoc u x) = u := by
        funext i
        exact Fin.snoc_castSucc ..
      simp_rw [step π s n, rest, Fin.snoc_last]
      rw [← Finset.mul_sum]
      suffices hs : (∑ x : S × A, (if hn : 0 < n then M.P (((Fin.snoc u x : Fin (n+1) → S × A)) ⟨n-1,by omega⟩).1
          (((Fin.snoc u x : Fin (n+1) → S × A)) ⟨n-1,by omega⟩).2 x.1 else if x.1 = s then 1 else 0) *
          π.act (List.ofFn u) x.1 x.2) = 1 by rw [hs, mul_one]
      rw [Fintype.sum_prod_type]
      by_cases hn : 0 < n
      · have prv (x : S × A) : (Fin.snoc u x : Fin (n+1) → S × A) ⟨n-1,by omega⟩ = u ⟨n-1,by omega⟩ :=
          Fin.snoc_castSucc (α := fun _ : Fin (n+1) => S × A) x u ⟨n-1,by omega⟩
        simp_rw [dif_pos hn, prv, ← Finset.mul_sum, π.sum_one, mul_one]
        exact M.sum_one ..
      · simp [hn, ← Finset.mul_sum, π.sum_one]
    have pos (π : StochPolicy S A) (s : S) {n : ℕ} (v : Fin n → S × A) :
        0 ≤ prefixProb M π s v := by
      unfold prefixProb
      apply mul_nonneg
      · split <;> norm_num
      · apply Finset.prod_nonneg
        intro i _
        apply mul_nonneg (π.nonneg ..)
        split
        · apply M.nonneg
        · norm_num
    let E (π : StochPolicy S A) (s : S) {n : ℕ} (f : (Fin n → S × A) → ℝ) :=
      ∑ u, f u * prefixProb M π s u
    have liftE (π : StochPolicy S A) (s : S) {n m : ℕ} (hm : n ≤ m)
        (f : (Fin n → S × A) → ℝ) :
        E π s (fun v => f (cut hm v)) = E π s f := by
      induction m, hm using Nat.le_induction with
      | base => rfl
      | succ m hm ih =>
        unfold E at ih ⊢
        rw [← (Fin.snocEquiv (fun _ : Fin (m+1) => S × A)).sum_comp, Fintype.sum_prod_type,
          Finset.sum_comm]
        have eq (u : Fin m → S × A) (x : S × A) :
            cut (Nat.le_succ_of_le hm) (Fin.snoc u x) = cut hm u := by
          funext i
          exact Fin.snoc_castSucc (α := fun _ : Fin (m+1) => S × A) x u (Fin.castLE hm i)
        change (∑ u : Fin m → S × A, ∑ x : S × A,
          f (cut _ (Fin.snoc u x)) * prefixProb M π s (Fin.snoc u x)) = _
        simp_rw [eq, ← Finset.mul_sum, mass]
        exact ih
    have compareE (π : StochPolicy S A) (s : S) {n m : ℕ} (hm : n ≤ m)
        (f : (Fin n → S × A) → ℝ) (g : (Fin m → S × A) → ℝ)
        (hle : ∀ v, f (cut hm v) ≤ g v) : E π s f ≤ E π s g := by
      rw [← liftE π s hm f]
      exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hle v) (pos π s v)
    let val (r : ℕ) := M.P s a s' ^ r * (1 - M.P s a s') ^ (n-r)
    let shift (π : StochPolicy S A) (z : S × A) : StochPolicy S A :=
      ⟨fun h x c => π.act (z :: h) x c, fun _ _ _ => π.nonneg .., fun _ _ => π.sum_one ..⟩
    have headFactor (π : StochPolicy S A) (x : S) (c : A) {t : ℕ}
        (v : Fin (t+1) → S × A) :
        prefixProb M π x (Fin.cons (x,c) v) =
          π.act [] x c * M.P x c (v 0).1 * prefixProb M (shift π (x,c)) (v 0).1 v := by
      let u : Fin (t+2) → S × A := Fin.cons (x,c) v
      have hist (i : Fin (t+1)) : histBefore u i.succ = (x,c) :: histBefore v i := by
        unfold histBefore
        rw [List.ofFn_succ]
        congr 1
      unfold prefixProb
      rw [if_pos (by intro h; rfl), one_mul, Fin.prod_univ_succ]
      rw [if_pos (by intro h; rfl), one_mul]
      have h0 : histBefore u 0 = [] := rfl
      change (π.act (histBefore u 0) (u 0).1 (u 0).2 * _) * _ = _
      rw [h0]
      simp only [u, Fin.cons_zero, Fin.val_zero, Nat.zero_add, Nat.lt_add_one_iff,
        show 1 ≤ t+1 by omega, dite_true, Nat.zero_lt_succ, forall_const, ite_true, one_mul]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      change π.act (histBefore u i.succ) _ _ * _ = _
      rw [hist]
      congr 1
      split <;> rename_i h
      · rw [dif_pos (by simp only [Fin.val_succ] at h ⊢; omega)]
        rfl
      · rw [dif_neg (by simp only [Fin.val_succ] at h ⊢; omega)]
    have parseAt (τ : ℕ → S × A) (t : ℕ) (e : Bool) (l : List Bool) :
        seqSat τ (visitSeq s a s' (e :: l)) t ↔
          ∃ u, t ≤ u ∧ (∀ j, t ≤ j → j < u → τ j ≠ (s,a)) ∧
            τ u = (s,a) ∧
            (τ (u+1)).1 ∈ (if e then ({s'} : Set S) else {s'}ᶜ) ∧
            seqSat τ (visitSeq s a s' l) (u+1) := by
      simp [visitSeq, seqSat, evVisit, nextIn, opNext, opEventually, opNow]
    have reindex (τ : ℕ → S × A) (w : List Bool) (t : ℕ) :
        seqSat (fun j => τ (j+1)) (visitSeq s a s' w) t ↔
        seqSat τ (visitSeq s a s' w) (t+1) := by
      induction w generalizing t with
      | nil => simp [visitSeq,seqSat]
      | cons e l ih =>
        rw [parseAt, parseAt]
        constructor
        · rintro ⟨u,ht,ha,hu,hb,hl⟩
          refine ⟨u+1,by omega,?_,hu,hb,(ih _).mp hl⟩
          rintro (_ | j) hj hju
          · omega
          · exact ha j (by omega) (by omega)
        · rintro ⟨(_ | u),ht,ha,hu,hb,hl⟩
          · omega
          · exact ⟨u,by omega,fun j hj hju => ha (j+1) (by omega) (by omega),hu,hb,(ih _).mpr hl⟩
    have firstStep (τ : ℕ → S × A) (e : Bool) (l : List Bool) :
        seqSat τ (visitSeq s a s' (e :: l)) 0 ↔
        if τ 0 = (s,a) then
          (τ 1).1 ∈ (if e then ({s'} : Set S) else {s'}ᶜ) ∧
          seqSat (fun j => τ (j+1)) (visitSeq s a s' l) 0
        else seqSat (fun j => τ (j+1)) (visitSeq s a s' (e :: l)) 0 := by
      rw [reindex, reindex, parseAt]
      by_cases h : τ 0 = (s,a) <;> simp only [h, if_true, if_false] 
      · constructor
        · rintro ⟨u,_,ha,_,hb,hl⟩
          have hu : u = 0 := by by_contra! hn; exact ha 0 (by omega) (by omega) h
          subst u
          exact ⟨hb,hl⟩
        · rintro ⟨hb,hl⟩
          exact ⟨0,by omega,by omega,h,hb,hl⟩
      · rw [parseAt]
        constructor
        · rintro ⟨u,_,ha,hu,hb,hl⟩
          refine ⟨u,?_,fun j _ hj => ha j (by omega) hj,hu,hb,hl⟩
          by_contra! hh
          exact h ((show u = 0 by omega) ▸ hu)
        · rintro ⟨u,_,ha,hu,hb,hl⟩
          refine ⟨u,by omega,?_,hu,hb,hl⟩
          rintro (_ | j) _ hj
          · exact h
          · exact ha _ (by omega) hj
    let Test (B : (ℕ → S × A) → Prop) {t : ℕ} (v : Fin t → S × A) :=
      ∀ τ : ℕ → S × A, (∀ i : Fin t, τ i = v i) → B τ
    let prob (π : StochPolicy S A) (B : (ℕ → S × A) → Prop) (x : S) (t : ℕ) :=
      ∑ v : Fin t → S × A, if Test B v then prefixProb M π x v else 0
    let prepend (z : S × A) (τ : ℕ → S × A) : ℕ → S × A := fun i => match i with | 0 => z | j+1 => τ j
    have preTest (B : (ℕ → S × A) → Prop) (z : S × A) {t : ℕ} (v : Fin t → S × A) :
        Test B (Fin.cons z v) ↔ Test (fun τ => B (prepend z τ)) v := by
      constructor
      · intro h τ ht
        apply h (prepend z τ)
        exact Fin.cases (by rfl) (fun i => (ht i).trans (Fin.cons_succ (α := fun _ : Fin (t+1) => S × A) z v i).symm)
      · intro h τ ht
        have he : prepend z (fun i => τ (i+1)) = τ := by
          funext i
          cases i with
          | zero => exact (ht 0).symm
          | succ i => rfl
        rw [← he]
        exact h (fun j => τ (j+1)) (fun i => (ht i.succ).trans (Fin.cons_succ ..))
    have wrong (π : StochPolicy S A) (x : S) {t : ℕ} (v : Fin (t+1) → S × A) (h : (v 0).1 ≠ x) :
        prefixProb M π x v = 0 := by
      unfold prefixProb
      rw [if_neg (fun hh => h (hh (by omega))), zero_mul]
    have probStep (π : StochPolicy S A) (B : (ℕ → S × A) → Prop) (x : S) (t : ℕ) :
        prob π B x (t+2) = ∑ c, π.act [] x c * ∑ y, M.P x c y *
          prob (shift π (x,c)) (fun τ => B (prepend (x,c) τ)) y (t+1) := by
      unfold prob
      rw [← (Fin.consEquiv (fun _ : Fin (t+2) => S × A)).sum_comp, Fintype.sum_prod_type,
        Fintype.sum_prod_type]
      change (∑ z : S, ∑ c : A, ∑ v : Fin (t+1) → S × A,
        if Test B (Fin.cons (z,c) v) then prefixProb M π x (Fin.cons (z,c) v) else 0) = _
      rw [Finset.sum_eq_single x]
      · apply Finset.sum_congr rfl
        intro c _
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro v _
        rw [Finset.sum_eq_single (v 0).1, preTest, headFactor]
        · split <;> simp [mul_assoc]
        · intro y _ hy
          simp [wrong _ y v (Ne.symm hy)]
        · simp
      · intro z _ hz
        apply Finset.sum_eq_zero
        intro c _
        apply Finset.sum_eq_zero
        intro v _
        simp [wrong _ x (Fin.cons (z,c) v) (by simpa using hz)]
      · simp
    let Pinf (π : StochPolicy S A) (B : (ℕ → S × A) → Prop) (x : S) := ⨆ t, prob π B x t
    let flag (B : (ℕ → S × A) → Prop) {t : ℕ} (v : Fin t → S × A) : ℝ := if Test B v then 1 else 0
    have probE (π : StochPolicy S A) (B : (ℕ → S × A) → Prop) (x : S) (t : ℕ) :
        prob π B x t = E π x (@flag B t) := by simp [prob,E,flag,ite_mul]
    have totalE (π : StochPolicy S A) (x : S) (t : ℕ) : E π x (fun _ : Fin t → S × A => (1 : ℝ)) = 1 := by
      have heq := liftE π x (Nat.zero_le t) (fun _ => (1 : ℝ))
      exact heq.trans (by simp [E,prefixProb])
    have probBound (π : StochPolicy S A) (B : (ℕ → S × A) → Prop) (x : S) (t : ℕ) :
        prob π B x t ≤ 1 := by
      rw [probE, ← totalE π x t]
      apply compareE π x (le_refl t)
      intro v
      unfold flag
      split <;> norm_num
    have probMono (π : StochPolicy S A) (B : (ℕ → S × A) → Prop) (x : S) : Monotone (prob π B x) := by
      intro t m hm
      rw [probE,probE]
      apply compareE π x hm
      intro v
      have ext : Test B (cut hm v) → Test B v :=
        fun h τ ht => h τ (fun i => ht (Fin.castLE hm i))
      unfold flag
      split_ifs <;> norm_num <;> tauto
    have probConv (π : StochPolicy S A) (B : (ℕ → S × A) → Prop) (x : S) :
        Filter.Tendsto (prob π B x) Filter.atTop (nhds (Pinf π B x)) :=
      tendsto_atTop_ciSup (probMono π B x) ⟨1,Set.forall_mem_range.mpr (probBound π B x)⟩
    have Pstep (π : StochPolicy S A) (B : (ℕ → S × A) → Prop) (x : S) :
        Pinf π B x = ∑ c, π.act [] x c * ∑ y, M.P x c y *
          Pinf (shift π (x,c)) (fun τ => B (prepend (x,c) τ)) y := by
      have h := (probConv π B x).comp (Filter.tendsto_add_atTop_nat 2)
      change Filter.Tendsto (fun t => prob π B x (t+2)) _ _ at h
      simp_rw [probStep] at h
      apply tendsto_nhds_unique h
      apply tendsto_finsetSum
      intro c _
      apply Filter.Tendsto.const_mul
      apply tendsto_finsetSum
      intro y _
      exact ((probConv _ _ _).comp (Filter.tendsto_add_atTop_nat 1)).const_mul _
    have bridge (π : StochPolicy S A) (g : CompGoal S A) (x : S) :
        goalProb M π g x = Pinf π (compSat g) x := by
      unfold goalProb Pinf
      congr 1
      funext t
      unfold probUpTo prob
      apply Finset.sum_congr rfl
      intro v _
      have hh : Decides g (List.ofFn v) ↔ Test (compSat g) v := by
        constructor
        · intro h τ ht
          apply h τ
          intro i hi
          simpa using ht ⟨i,by simpa using hi⟩
        · intro h τ ht
          exact h τ (fun i => by simpa using ht i (by simpa using i.isLt))
      simp only [hh]
    let Sat (w : List Bool) (τ : ℕ → S × A) := seqSat τ (visitSeq s a s' w) 0
    let ok (e : Bool) (y : S) := y ∈ (if e then ({s'} : Set S) else {s'}ᶜ)
    let q (e : Bool) := if e then M.P s a s' else 1 - M.P s a s'
    let weight (w : List Bool) := (w.map q).prod
    have rowBit (e : Bool) : (∑ y : S, if ok e y then M.P s a y else 0) = q e := by
      cases e
      · have hh : (∑ y : S, if ok false y then M.P s a y else 0) +
              (∑ y : S, if y = s' then M.P s a y else 0) = 1 := by
            rw [← Finset.sum_add_distrib, ← M.sum_one s a]
            apply Finset.sum_congr rfl
            intro y _
            by_cases h : y = s' <;> simp [ok,h]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at hh
        change _ = 1 - M.P s a s'
        linarith
      · simp [ok,q]
    have qpos (e : Bool) : 0 ≤ q e := by
      rw [← rowBit]
      exact Finset.sum_nonneg fun i _ => by split <;> first | exact M.nonneg .. | exact le_rfl
    have wpos (w : List Bool) : 0 ≤ weight w := by
      apply List.prod_nonneg
      intro z hz
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp hz
      exact qpos e
    have full (w : List Bool) (all : ∀ e ∈ w, ∀ y, ok e y) : weight w = 1 := by
      induction w with
      | nil => rfl
      | cons e w ih =>
        have hh : q e = 1 := by simpa [← rowBit, all e (by simp)] using M.sum_one s a
        simpa [weight,hh] using ih (fun c hc => all c (by simp [hc]))
    have oneBound (π : StochPolicy S A) (x : S) (w : List Bool) :
        prob π (Sat w) x 1 ≤ weight w := by
      by_cases hw : weight w = 1
      · rw [hw]
        exact probBound .. 
      · have no (v : Fin 1 → S × A) : ¬ Test (Sat w) v := by
          intro hv
          apply hw
          apply full
          intro e he y
          let τ := prepend (v 0) (fun _ => (y,a))
          have sat : Sat w τ := hv τ (fun i => by fin_cases i; rfl)
          have aux (l : List Bool) (t : ℕ) (h : seqSat τ (visitSeq s a s' l) t) :
              ∀ c ∈ l, ok c y := by
            induction l generalizing t with
            | nil => simp
            | cons c l ih =>
              obtain ⟨u,_,_,_,hb,hl⟩ := (parseAt ..).mp h
              exact List.forall_mem_cons.mpr ⟨hb,ih _ hl⟩
          exact aux w 0 sat e he
        simpa [prob,no] using wpos w
    have probAt (π : StochPolicy S A) (B C : (ℕ → S × A) → Prop) (x : S)
        (h : ∀ τ : ℕ → S × A, (τ 0).1 = x → (B τ ↔ C τ)) (t : ℕ) :
        prob π B x (t+1) = prob π C x (t+1) := by
      unfold prob
      apply Finset.sum_congr rfl
      intro v _
      by_cases hx : (v 0).1 = x
      · have htest : Test B v ↔ Test C v := by
          constructor <;> intro hv τ ht
          · exact (h τ ((congrArg Prod.fst (ht 0)).trans hx)).mp (hv τ ht)
          · exact (h τ ((congrArg Prod.fst (ht 0)).trans hx)).mpr (hv τ ht)
        simp only [htest]
      · simp [wrong π x v hx]
    have nilProb (π : StochPolicy S A) (x : S) (t : ℕ) : prob π (Sat []) x t = 1 := by
      rw [probE, ← totalE π x t]
      congr 1
      funext v
      exact if_pos (fun _ _ => trivial)
    have noProb (π : StochPolicy S A) (x : S) (t : ℕ) :
        prob π (fun _ => False) x t = 0 := by
      have no (v : Fin t → S × A) : ¬ Test (fun _ => False) v := by
        intro h
        exact h (fun i => if hi : i < t then v ⟨i,hi⟩ else (x,a)) (by intro i; simp [i.isLt])
      simp [prob,no]
    have oneAction (π : StochPolicy S A) (z : S × A) (y : S) (e : Bool) (l : List Bool) (t : ℕ) :
        prob π (fun τ => Sat (e::l) (prepend z τ)) y (t+1) =
        if z = (s,a) then (if ok e y then prob π (Sat l) y (t+1) else 0)
        else prob π (Sat (e::l)) y (t+1) := by
      have deriv (τ : ℕ → S × A) : Sat (e::l) (prepend z τ) ↔
          if z = (s,a) then ok e (τ 0).1 ∧ Sat l τ else Sat (e::l) τ := firstStep .. 
      by_cases hz : z = (s,a)
      · rw [if_pos hz]
        by_cases he : ok e y
        · rw [if_pos he]
          exact probAt _ _ _ _ (fun τ ht => by simp only [deriv,if_pos hz,ht,he,true_and]) _
        · rw [if_neg he, ← noProb π y (t+1)]
          exact probAt _ _ _ _ (fun τ ht => by simp only [deriv,if_pos hz,ht,he,false_and]) _
      · rw [if_neg hz]
        exact probAt _ _ _ _ (fun τ _ => by rw [deriv,if_neg hz]) _
    have sumBit (e : Bool) (k : ℝ) :
        (∑ y, M.P s a y * (if ok e y then k else 0)) = q e * k := by
      rw [← rowBit, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : ok e y <;> simp [h]
    have upper (t : ℕ) (π : StochPolicy S A) (x : S) (w : List Bool) :
        prob π (Sat w) x (t+1) ≤ weight w := by
      induction t generalizing π x w with
      | zero => exact oneBound ..
      | succ t ih =>
        cases w with
        | nil => rw [nilProb]; exact le_rfl
        | cons e l =>
          rw [probStep]
          calc
            _ ≤ ∑ c, π.act [] x c * weight (e::l) := by
              apply Finset.sum_le_sum
              intro c _
              apply mul_le_mul_of_nonneg_left _ (π.nonneg ..)
              simp_rw [oneAction]
              by_cases h : (x,c) = (s,a)
              · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
                simp only [if_true]
                rw [show weight (e::l) = q e * weight l from rfl, ← sumBit]
                apply Finset.sum_le_sum
                intro y _
                apply mul_le_mul_of_nonneg_left _ (M.nonneg ..)
                split <;> first | exact ih .. | exact le_rfl
              · simp only [if_neg h]
                calc
                  _ ≤ ∑ y, M.P x c y * weight (e::l) := Finset.sum_le_sum fun y _ =>
                    mul_le_mul_of_nonneg_left (ih ..) (M.nonneg ..)
                  _ = _ := by rw [← Finset.sum_mul,M.sum_one,one_mul]
            _ = _ := by rw [← Finset.sum_mul,π.sum_one,one_mul]
    have upInf (π : StochPolicy S A) (x : S) (w : List Bool) : Pinf π (Sat w) x ≤ weight w :=
      le_of_tendsto ((probConv π (Sat w) x).comp (Filter.tendsto_add_atTop_nat 1))
        (Filter.Eventually.of_forall fun t => upper t π x w)
    have jump (π : StochPolicy S A) (z : S × A) (y : S) (e : Bool) (l : List Bool) :
        Pinf π (fun τ => Sat (e::l) (prepend z τ)) y =
        if z = (s,a) then (if ok e y then Pinf π (Sat l) y else 0)
        else Pinf π (Sat (e::l)) y := by
      have h := (probConv π (fun τ => Sat (e::l) (prepend z τ)) y).comp (Filter.tendsto_add_atTop_nat 1)
      change Filter.Tendsto (fun t => prob π _ y (t+1)) _ _ at h
      simp_rw [oneAction] at h
      split_ifs at h ⊢ <;> apply tendsto_nhds_unique h <;>
        first | exact (probConv _ _ _).comp (Filter.tendsto_add_atTop_nat 1) | exact tendsto_const_nhds
    let U : StochPolicy S A := ⟨fun _ _ _ => 1 / Fintype.card A, by intros; positivity,
      by intros; simp [Fintype.card_ne_zero]⟩
    have nilInf (π : StochPolicy S A) (x : S) : Pinf π (Sat []) x = 1 := by
      simp [Pinf,nilProb]
    have uniformVal (w : List Bool) (x : S) : Pinf U (Sat w) x = weight w := by
      induction w generalizing x with
      | nil => exact nilInf .. 
      | cons e l ih =>
        let V (x : S) := Pinf U (Sat (e::l)) x
        let k := weight (e::l)
        have bell (x : S) : V x = (∑ c : A, ∑ y, M.P x c y *
            (if (x,c) = (s,a) then (if ok e y then weight l else 0) else V y)) / Fintype.card A := by
          rw [show V x = _ from Pstep U (Sat (e::l)) x]
          change (∑ c, (1 / (Fintype.card A : ℝ)) * ∑ y, M.P x c y *
              Pinf U (fun τ => Sat (e::l) (prepend (x,c) τ)) y) = _
          simp_rw [jump,ih]
          rw [← Finset.mul_sum]
          ring
        have hd := Kfixed (fun y => k - V y) (fun y => sub_nonneg.mpr (upInf U y _)) (by
          intro z
          rw [bell z]
          unfold K
          rw [eq_sub_iff_add_eq, ← add_div, ← Finset.sum_add_distrib]
          have row (c : A) : (∑ y, M.P z c y * (if (z,c) = (s,a) then 0 else k - V y)) +
              (∑ y, M.P z c y * (if (z,c) = (s,a) then (if ok e y then weight l else 0) else V y)) = k := by
            by_cases h : (z,c) = (s,a)
            · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
              simp only [if_true,mul_zero,Finset.sum_const_zero,zero_add]
              exact sumBit .. 
            · simp only [if_neg h]
              rw [← Finset.sum_add_distrib]
              simp_rw [← mul_add, sub_add_cancel]
              rw [← Finset.sum_mul,M.sum_one,one_mul]
          simp_rw [row]
          simp [Fintype.card_ne_zero])
        exact (sub_eq_zero.mp (hd x)).symm
    have weightW (w : Fin n → Bool) : weight (List.ofFn w) = val (onesCount w) := by
      have card := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun i => w i = true)
      simp only [Finset.card_univ,Fintype.card_fin] at card
      unfold weight q val onesCount
      rw [List.map_ofFn,List.prod_ofFn]
      simp only [Function.comp_apply,Finset.prod_ite,Finset.prod_const]
      congr 2
      omega
    rw [bridge]
    have eqSat : compSat [visitSeq s a s' (List.ofFn w)] = Sat (List.ofFn w) := by
      funext τ
      simp [compSat, Sat]
    rw [eqSat]
    exact (uniformVal (List.ofFn w) s₀).trans (weightW w)
  exact fully M.toCMP hM

end GeneralAgentsPO

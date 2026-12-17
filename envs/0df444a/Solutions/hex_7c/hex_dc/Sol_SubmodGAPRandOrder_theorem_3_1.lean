-- Prove2me | solution 1 for SubmodGAPRandOrder.theorem_3_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:40:05.926399+00:00
-- url     : https://prove2.me/submissions/df0c9229-b031-4495-adcc-67c9c6447885
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_61.hex_9b.Thm_SubmodGAPRandOrder_lemma_3_5
open SubmodGAPRandOrder Filter Topology Finset
variable {n m : ℕ} (I : Instance n m) (t : ℕ) (π : Equiv.Perm (Fin n)) (o : Fin n → Option (Fin m))
private abbrev A (n m : ℕ) := Finset (Fin n × Fin m)

private lemma swap_state (s : ℕ) :
    alg2State I t π false o s = (alg2State I t π true o s).swap := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [alg2State, ih]
    split
    · rename_i hs
      unfold alg2Step
      cases tentAgent t o (⟨s,hs⟩ : Fin n) <;> simp only [Prod.fst_swap,Prod.snd_swap,Bool.false_eq_true,if_false,if_true]
      all_goals first | rfl | rw [add_comm]
      all_goals repeat' split
      all_goals rfl
    · rfl

private lemma load_ins (x : A n m) (i : Fin n) (v j : Fin m) (hf : (i,v) ∉ x) :
    I.load (insert (i,v) x) j = (if v = j then I.c i j else 0) + I.load x j := by
  by_cases h : v = j
  · subst j
    simp [Instance.load,filter_insert,hf]
  · simp [Instance.load,filter_insert,h]

private lemma load_union (x y : A n m) (hd : Disjoint x y) (j : Fin m) :
    I.load (x ∪ y) j = I.load x j + I.load y j := by
  unfold Instance.load
  rw [filter_union, sum_union (hd.mono (filter_subset _ _) (filter_subset _ _))]

private structure GapInv (s : ℕ) (x y : A n m) : Prop where
  join : x ∪ y = alg1State I t π o s
  disj : Disjoint x y
  past : ∀ e ∈ x ∪ y, (π.symm e.1).val < s
  degree : ∀ i, ((x ∪ y).filter (fun e => e.1 = i)).card ≤ 1
  xfit : ∀ j, I.load x j ≤ I.B j
  yfit : ∀ j, I.load y j ≤ I.B j
  spill : ∀ j, I.load x j + I.load y j ≤ I.B j → I.load y j = 0

private lemma invariant (s : ℕ) :
    GapInv I t π o s (alg2State I t π true o s).1 (alg2State I t π true o s).2 := by
  induction s with
  | zero =>
    constructor <;> simp [alg2State,alg1State,Instance.load, (I.B_pos _).le]
  | succ s ih =>
    let x := (alg2State I t π true o s).1
    let y := (alg2State I t π true o s).2
    change GapInv I t π o s x y at ih
    have skip (he : alg1State I t π o (s+1) = alg1State I t π o s) : GapInv I t π o (s+1) x y :=
      ⟨he ▸ ih.join, ih.disj, fun e h => Nat.lt_succ_of_lt (ih.past e h), ih.degree, ih.xfit, ih.yfit, ih.spill⟩
    by_cases hs : s < n
    · let k : Fin n := ⟨s,hs⟩
      simp only [alg2State, dif_pos hs, alg2Step]
      change GapInv I t π o (s+1) _ _
      cases ho : tentAgent t o k with
      | none =>
        simpa [k] using (show GapInv I t π o (s+1) x y from skip (by simp [alg1State,hs,alg1Step,←show k = ⟨s,hs⟩ from rfl,ho]))
      | some v =>
        have hload := load_union I x y ih.disj v
        rw [ih.join] at hload
        by_cases admit : I.load x v + I.load y v ≤ I.B v
        · have hins : alg1State I t π o (s+1) = insert (π k,v) (alg1State I t π o s) := by
            simp [alg1State,hs,alg1Step,←show k = ⟨s,hs⟩ from rfl,ho,hload,admit]
          have fresh : ∀ e ∈ x ∪ y, e.1 ≠ π k := by
            intro e he eq
            have := ih.past e he
            simp [eq,k] at this
          have fx : (π k,v) ∉ x := fun h => fresh _ (mem_union_left _ h) rfl
          have fy : (π k,v) ∉ y := fun h => fresh _ (mem_union_right _ h) rfl
          have past' : ∀ e ∈ insert (π k,v) (x ∪ y), (π.symm e.1).val < s+1 := by
            intro e he
            rcases mem_insert.mp he with rfl|he
            · simp [k]
            · exact Nat.lt_succ_of_lt (ih.past _ he)
          have deg' (i : Fin n) : ((insert (π k,v) (x ∪ y)).filter (fun e => e.1 = i)).card ≤ 1 := by
            by_cases hi : π k = i
            · subst i
              have := filter_eq_empty_iff.mpr fresh
              simp [filter_insert,this]
            · simpa [filter_insert,hi] using ih.degree i
          have spill0 := ih.spill v admit
          by_cases fit : I.c (π k) v + I.load x v ≤ I.B v
          · simp only [←show k = ⟨s,hs⟩ from rfl,show alg2State I t π true o s = (x,y) from rfl,admit,fit,if_true]
            change GapInv I t π o (s+1) (insert (π k,v) x) y
            constructor
            · rw [insert_union,ih.join,hins]
            · exact disjoint_insert_left.mpr ⟨fy,ih.disj⟩
            · simpa [insert_union] using past'
            · simpa [insert_union] using deg'
            · intro j
              rw [load_ins I _ _ _ _ fx]
              split
              next eq => simpa [←eq] using fit
              next => simpa using ih.xfit j
            · exact ih.yfit
            · intro j hj
              by_cases eq : v = j
              · simpa [←eq] using spill0
              · apply ih.spill j
                simpa [load_ins I _ _ _ _ fx,eq] using hj
          · simp only [←show k = ⟨s,hs⟩ from rfl,show alg2State I t π true o s = (x,y) from rfl,admit,fit,if_true,if_false]
            change GapInv I t π o (s+1) x (insert (π k,v) y)
            constructor
            · rw [union_insert,ih.join,hins]
            · exact disjoint_insert_right.mpr ⟨fx,ih.disj⟩
            · simpa [union_insert] using past'
            · simpa [union_insert] using deg'
            · exact ih.xfit
            · intro j
              rw [load_ins I _ _ _ _ fy]
              by_cases eq : v = j
              · subst j
                simpa [spill0] using I.c_le_B (π k) v
              · simpa [eq] using ih.yfit j
            · intro j hj
              rw [load_ins I _ _ _ _ fy] at *
              by_cases eq : v = j
              · subst j
                simp [spill0] at hj
                linarith
              · simp [eq] at *
                exact ih.spill j hj
        · simp only [←show k = ⟨s,hs⟩ from rfl,show alg2State I t π true o s = (x,y) from rfl,admit,if_false]
          exact skip (by simp [alg1State,hs,alg1Step,←show k = ⟨s,hs⟩ from rfl, ho,hload,admit])
    · simpa [alg2State,hs,x,y] using skip (by simp [alg1State,hs])

private lemma run_mass {n : ℕ} {D : Type} [Fintype D] (P : Equiv.Perm (Fin n) → Fin n → PMF (Option D))
    (π : Equiv.Perm (Fin n)) (b : Bool) (o : Fin n → Option D) :
    runDist P (π,b,o) = PMF.uniformOfFintype _ π * (PMF.uniformOfFintype Bool b * drawDist (P π) o) := by
  classical
  simp [runDist, PMF.pure_apply, Prod.ext_iff, mul_ite]
  rw [Finset.sum_eq_single π]
  · cases b <;> simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

private lemma feasible_out (r : Run n (Fin m)) : I.Feasible (alg2Out I t r) := by
  obtain ⟨π,b,o⟩ := r
  have H := invariant I t π o n
  let xy := alg2State I t π true o n
  have deg (z : A n m) (hz : z ⊆ xy.1 ∪ xy.2) (i : Fin n) :
      (z.filter (fun e => e.1 = i)).card ≤ 1 :=
    (card_le_card (filter_subset_filter _ hz)).trans (H.degree i)
  cases b
  · simpa [alg2Out,swap_state,xy] using
      (show I.Feasible xy.2 from ⟨H.yfit,deg _ subset_union_right⟩)
  · exact ⟨H.xfit,deg _ subset_union_left⟩

private lemma halves (sub : Subroutine n m) :
    expect (gapRunDist I sub t) (fun r => I.f (alg1Out I t r)) ≤
    2 * expect (gapRunDist I sub t) (fun r => I.f (alg2Out I t r)) := by
  classical
  simp only [SubmodGAPRandOrder.expect,Fintype.sum_prod_type,Fintype.sum_bool, Finset.mul_sum,
    ←Finset.sum_add_distrib, mul_add]
  apply sum_le_sum
  intro π _
  apply sum_le_sum
  intro o _
  have H := invariant I t π o n
  let xy := alg2State I t π true o n
  have hsub := I.f_nms.2.2 xy.1 xy.2
  have hinter : xy.1 ∩ xy.2 = ∅ := disjoint_iff_inter_eq_empty.mp H.disj
  rw [hinter,I.f_nms.1,add_zero,H.join] at hsub
  simp only [alg1Out,alg2Out,gapRunDist, run_mass, PMF.uniformOfFintype_apply,swap_state,Prod.fst_swap]
  have weighted (w : ℝ) (hw : 0 ≤ w) : w * I.f (alg1State I t π o n) + w * I.f (alg1State I t π o n) ≤
      2*(w*I.f xy.1) + 2*(w*I.f xy.2) := by
    linarith only [mul_le_mul_of_nonneg_left hsub hw]
  exact weighted _ ENNReal.toReal_nonneg

theorem solution :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ (n m : ℕ) (I : Instance n m) (sub : Subroutine n m) (β : ℝ), 0 ≤ β → β ≤ 1 →
        IsApproxSubroutine sub β →
        (∀ r : Run n (Fin m), I.Feasible (alg2Out I (gapThreshold n) r)) ∧
        (β * (1 / Real.sqrt (Real.exp 1) - 1 / 2) - ε n) * I.opt ≤
          expect (gapRunDist I sub (gapThreshold n))
            (fun r => I.f (alg2Out I (gapThreshold n) r)) := by
  obtain ⟨δ,hδ,h⟩ := SubmodGAPRandOrder.lemma_3_5
  refine ⟨fun n => |δ n|/2, by simpa using hδ.abs.div_const 2, ?_⟩
  intro n m I sub β h0 h1 hs
  refine ⟨feasible_out I _,?_⟩
  have ho : 0 ≤ I.opt := by
    rw [←I.f_nms.1]
    apply le_sup'
    simpa using I.feasibleOn_empty univ
  have he : β * δ n ≤ |δ n| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) h0).trans (by simpa using mul_le_mul_of_nonneg_right h1 (abs_nonneg (δ n)))
  have hv := (h n m I sub β h0 h1 hs).trans (halves I _ sub)
  have hx := mul_le_mul_of_nonneg_right he ho
  simp only [div_eq_mul_inv] at hv ⊢
  linarith only [hv,hx]

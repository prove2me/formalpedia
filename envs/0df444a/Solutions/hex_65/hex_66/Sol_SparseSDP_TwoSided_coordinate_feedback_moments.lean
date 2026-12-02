-- Prove2me | solution 1 for SparseSDP.TwoSided.coordinate_feedback_moments
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T16:41:47.361825+00:00
-- url     : https://prove2.me/submissions/cdb5ad92-3a05-4527-bd3f-03ae374741bd

import Theorems.hex_43.hex_87.Thm_SparseSDP_TwoSided_sampleCat_correct
import Definitions.hex_3d.hex_6c.Def_SparseSDP_TwoSided_gappedSearch
import Definitions.hex_65.hex_b4.Def_SparseSDP_TwoSided_sphereLaw
import Theorems.hex_09.hex_81.Thm_SparseSDP_TwoSided_lemma_3_2
open Matrix
namespace SparseSDP.TwoSided
abbrev SearchState (σ : Type) := ℝ × ℝ × σ × List (Query σ)

noncomputable def searchStep {σ : Type} (solve : ℝ → Prog σ) (cert : ℝ → σ → Prog ℝ)
    (η ζ : ℝ) (_ : ℕ) (st : SearchState σ) : Prog (ForInStep (SearchState σ)) := do
  tick 3
  if st.2.1-st.1 ≤ η then pure (.done (st.1,st.2.1,st.2.2.1,st.2.2.2))
  else
    let g ← op 2 ((st.1+st.2.1)/2)
    let y ← solve g
    let c ← cert g y
    tick 3
    let qs' := st.2.2.2 ++ [⟨g,c,y⟩]
    if 0 ≤ c+ζ then pure (.yield (g,st.2.1,y,qs'))
    else pure (.yield (st.1,g,st.2.2.1,qs'))

noncomputable def searchLoop {σ : Type} (solve : ℝ → Prog σ) (cert : ℝ → σ → Prog ℝ)
    (η ζ : ℝ) : ℕ → SearchState σ → Tape → ℕ → ℕ → (SearchState σ × ℕ) × ℕ
  | 0, st, _, cur, cnt => ((st,cur),cnt)
  | k+1, st, tape, cur, cnt =>
    if st.2.1 - st.1 ≤ η then ((st,cur),cnt+3)
    else
      let g := (st.1+st.2.1)/2
      let y := (solve g).exec tape cur (cnt+5)
      let c := (cert g y.1.1).exec tape y.1.2 y.2
      let qs := st.2.2.2 ++ [⟨g,c.1.1,y.1.1⟩]
      let st' := if 0 ≤ c.1.1+ζ then (g,st.2.1,y.1.1,qs) else (st.1,g,st.2.2.1,qs)
      searchLoop solve cert η ζ k st' tape c.1.2 (c.2+3)

lemma exec_bind {α β : Type} (p : Prog α) (f : α → Prog β) (tape : Tape) (cur cnt : ℕ) :
    (p >>= f).exec tape cur cnt =
      let out := p.exec tape cur cnt
      (f out.1.1).exec tape out.1.2 out.2 := rfl

lemma exec_pure {α : Type} (v : α) (tape : Tape) (cur cnt : ℕ) :
    (pure v : Prog α).exec tape cur cnt = ((v,cur),cnt) := rfl

lemma exec_op {α : Type} (k : ℕ) (v : α) (tape : Tape) (cur cnt : ℕ) :
    (op k v).exec tape cur cnt = ((v,cur),cnt+k) := rfl

lemma exec_tick (k : ℕ) (tape : Tape) (cur cnt : ℕ) :
    (tick k).exec tape cur cnt = (((),cur),cnt+k) := rfl

lemma exec_step {σ : Type} (solve : ℝ → Prog σ) (cert : ℝ → σ → Prog ℝ)
    (η ζ : ℝ) (x : ℕ) (st : SearchState σ) (tape : Tape) (cur cnt : ℕ) :
    (searchStep solve cert η ζ x st).exec tape cur cnt =
      if st.2.1-st.1 ≤ η then ((.done st,cur),cnt+3)
      else
        let g := (st.1+st.2.1)/2
        let y := (solve g).exec tape cur (cnt+5)
        let c := (cert g y.1.1).exec tape y.1.2 y.2
        let qs := st.2.2.2 ++ [⟨g,c.1.1,y.1.1⟩]
        let st' := if 0 ≤ c.1.1+ζ then (g,st.2.1,y.1.1,qs) else (st.1,g,st.2.2.1,qs)
        ((.yield st',c.1.2),c.2+3) := by
  rcases st with ⟨L,U,keep,qs⟩
  unfold searchStep
  rw [exec_bind, exec_tick]
  dsimp only
  by_cases h : U-L ≤ η
  · rw [if_pos h, if_pos h, exec_pure]
  · rw [if_neg h, if_neg h, exec_bind, exec_op]
    dsimp only
    rw [exec_bind]
    dsimp only
    rw [exec_bind]
    dsimp only
    rw [exec_bind, exec_tick]
    dsimp only
    simp only [Nat.add_assoc, Nat.reduceAdd]
    split <;> rw [exec_pure]

lemma forIn_searchStep {σ : Type} (solve : ℝ → Prog σ) (cert : ℝ → σ → Prog ℝ)
    (η ζ : ℝ) (xs : List ℕ) (st : SearchState σ) (tape : Tape) (cur cnt : ℕ) :
    (forIn xs st (searchStep solve cert η ζ)).exec tape cur cnt =
      searchLoop solve cert η ζ xs.length st tape cur cnt := by
  induction xs generalizing st cur cnt with
  | nil => rw [List.forIn_nil]; rfl
  | cons x xs ih =>
    rw [List.forIn_cons, exec_bind, exec_step]
    by_cases h : st.2.1-st.1 ≤ η
    · simp only [h, ↓reduceIte, List.length_cons, searchLoop, exec_pure]
    · simp only [h, ↓reduceIte, List.length_cons, searchLoop]
      exact ih _ _ _
structure SearchGeom {σ : Type} (lo hi ζ : ℝ) (st : SearchState σ) : Prop where
  lower : lo ≤ st.1
  upper : st.2.1 ≤ hi
  ordered : st.1 ≤ st.2.1
  range : ∀ q ∈ st.2.2.2, lo ≤ q.g ∧ q.g ≤ hi
  retained : ∃ q ∈ st.2.2.2, q.g = st.1 ∧ q.sol = st.2.2.1 ∧ (q.g=lo ∨ 0 ≤ q.cert+ζ)

lemma searchLoop_spec {σ : Type} (solve : ℝ → Prog σ) (cert : ℝ → σ → Prog ℝ)
    (η ζ lo hi : ℝ) (k : ℕ) (st : SearchState σ) (tape : Tape) (cur cnt : ℕ)
    (hgeom : SearchGeom lo hi ζ st) :
    let out := (searchLoop solve cert η ζ k st tape cur cnt).1.1
    SearchGeom lo hi ζ out ∧ st.2.2.2 ⊆ out.2.2.2 ∧
    out.2.2.2.length ≤ st.2.2.2.length+k ∧
    out.2.1-out.1 ≤ max η ((st.2.1-st.1)/(2:ℝ)^k) ∧
    ∀ opt upper : ℝ, opt ≤ st.2.1 → st.1 ≤ upper →
      (∀ q ∈ out.2.2.2, (q.g ≤ opt → 0 ≤ q.cert+ζ) ∧
        (0 ≤ q.cert+ζ → q.g ≤ upper)) → opt ≤ out.2.1 ∧ out.1 ≤ upper := by
  induction k generalizing st cur cnt with
  | zero =>
    dsimp only [searchLoop]
    refine ⟨hgeom, List.Subset.refl _, by omega, ?_, ?_⟩
    · simpa only [pow_zero, div_one] using le_max_right η (st.2.1-st.1)
    · intro opt upper ho hu hq
      exact ⟨ho,hu⟩
  | succ k ih =>
    dsimp only [searchLoop]
    split
    next hstop =>
      refine ⟨hgeom, List.Subset.refl _, by dsimp only; omega, hstop.trans (le_max_left _ _), ?_⟩
      intro opt upper ho hu hq
      exact ⟨ho,hu⟩
    next hgo =>
      let g := (st.1+st.2.1)/2
      let y := (solve g).exec tape cur (cnt+5)
      let c := (cert g y.1.1).exec tape y.1.2 y.2
      let q : Query σ := ⟨g,c.1.1,y.1.1⟩
      have hgl : st.1 ≤ g := by dsimp [g]; linarith [hgeom.ordered]
      have hgu : g ≤ st.2.1 := by dsimp [g]; linarith [hgeom.ordered]
      have hrange : ∀ z ∈ st.2.2.2 ++ [q], lo ≤ z.g ∧ z.g ≤ hi := by
        intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact hgeom.range z hz
        · have he : z=q := by simpa using hz
          subst z
          exact ⟨hgeom.lower.trans hgl, hgu.trans hgeom.upper⟩
      by_cases ha : 0 ≤ c.1.1+ζ
      · simp only [show 0 ≤ ((cert ((st.1+st.2.1)/2)
          ((solve ((st.1+st.2.1)/2)).exec tape cur (cnt+5)).1.1).exec tape
          ((solve ((st.1+st.2.1)/2)).exec tape cur (cnt+5)).1.2
          ((solve ((st.1+st.2.1)/2)).exec tape cur (cnt+5)).2).1.1+ζ from ha, ↓reduceIte]
        have hg' : SearchGeom lo hi ζ (g,st.2.1,y.1.1,st.2.2.2++[q]) :=
          ⟨hgeom.lower.trans hgl,hgeom.upper,hgu,hrange,⟨q,by simp,rfl,rfl,Or.inr ha⟩⟩
        obtain ⟨hgout,hsub,hlen,hw,hsem⟩ := ih (g,st.2.1,y.1.1,st.2.2.2++[q]) c.1.2 (c.2+3) hg'
        refine ⟨hgout, ?_, ?_, ?_, ?_⟩
        · intro z hz
          exact hsub (List.mem_append_left _ hz)
        · simpa only [List.length_append, List.length_singleton, Nat.add_assoc,
            Nat.add_comm, Nat.add_left_comm] using hlen
        · convert hw using 1
          congr 1
          dsimp [g]
          rw [pow_succ]
          ring
        · intro opt upper ho hu hq
          have hqa := (hq q (hsub (by simp))).2 ha
          exact hsem opt upper ho hqa hq
      · simp only [show ¬0 ≤ ((cert ((st.1+st.2.1)/2)
          ((solve ((st.1+st.2.1)/2)).exec tape cur (cnt+5)).1.1).exec tape
          ((solve ((st.1+st.2.1)/2)).exec tape cur (cnt+5)).1.2
          ((solve ((st.1+st.2.1)/2)).exec tape cur (cnt+5)).2).1.1+ζ from ha, ↓reduceIte]
        have hg' : SearchGeom lo hi ζ (st.1,g,st.2.2.1,st.2.2.2++[q]) := by
          refine ⟨hgeom.lower,hgu.trans hgeom.upper,hgl,hrange,?_⟩
          obtain ⟨z,hz,hzl,hzs,hzc⟩ := hgeom.retained
          exact ⟨z,List.mem_append_left _ hz,hzl,hzs,hzc⟩
        obtain ⟨hgout,hsub,hlen,hw,hsem⟩ := ih (st.1,g,st.2.2.1,st.2.2.2++[q]) c.1.2 (c.2+3) hg'
        refine ⟨hgout, ?_, ?_, ?_, ?_⟩
        · intro z hz
          exact hsub (List.mem_append_left _ hz)
        · simpa only [List.length_append, List.length_singleton, Nat.add_assoc,
            Nat.add_comm, Nat.add_left_comm] using hlen
        · convert hw using 1
          congr 1
          dsimp [g]
          rw [pow_succ]
          ring
        · intro opt upper ho hu hq
          have hqa := (hq q (hsub (by simp))).1
          have hopt : opt ≤ g := by
            by_contra h
            exact ha (hqa (le_of_lt (lt_of_not_ge h)))
          exact hsem opt upper hopt hu hq

lemma gappedSearch_exec {σ : Type} (solve : ℝ → Prog σ) (cert : ℝ → σ → Prog ℝ)
    (R η ζ : ℝ) (tape : Tape) (cur cnt : ℕ) :
    (gappedSearch solve cert R η ζ).exec tape cur cnt =
      let K := searchBudget R η
      let y := (solve (-R)).exec tape cur (cnt+6)
      let c := (cert (-R) y.1.1).exec tape y.1.2 y.2
      let out := searchLoop solve cert η ζ (K-1) (-R,R,y.1.1,[⟨-R,c.1.1,y.1.1⟩]) tape c.1.2 c.2
      ((⟨out.1.1.1,out.1.1.2.2.1,out.1.1.2.2.2⟩,out.1.2),out.2) := by
  unfold gappedSearch
  rw [exec_bind, exec_op]
  dsimp only
  rw [exec_bind]
  dsimp only
  rw [exec_bind]
  dsimp only
  rw [exec_bind]
  let yy := (solve (-R)).exec tape cur (cnt+6)
  let cc := (cert (-R) yy.1.1).exec tape yy.1.2 yy.2
  have hh := forIn_searchStep solve cert η ζ (List.range (searchBudget R η-1))
    (-R,R,yy.1.1,[⟨-R,cc.1.1,yy.1.1⟩]) tape cc.1.2 cc.2
  unfold searchStep at hh
  rw [hh]
  rw [List.length_range]
  rfl

lemma searchBudget_width (R η : ℝ) (hR : 0 < R) (hη : 0 < η) :
    2*R/(2:ℝ)^(searchBudget R η-1) ≤ η := by
  have hx : 0 < 2*R/η := by positivity
  have hh := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) hx).mp
    (Nat.le_ceil (Real.logb 2 (2*R/η)))
  rw [Real.rpow_natCast] at hh
  have he : searchBudget R η-1 = ⌈Real.logb 2 (2*R/η)⌉₊ := by
    unfold searchBudget
    omega
  rw [he]
  apply (div_le_iff₀ (by positivity : (0:ℝ)<2^⌈Real.logb 2 (2*R/η)⌉₊)).mpr
  have := (div_le_iff₀ hη).mp hh
  nlinarith

end SparseSDP.TwoSided

open Matrix MeasureTheory ProbabilityTheory
namespace SparseSDP.TwoSided
noncomputable def catStep {k : ℕ} (w : Vec k) (rr : ℝ) (i : Fin k)
    (st : ℝ × Fin k) : Prog (ForInStep (ℝ × Fin k)) := do
  tick 1
  let cum ← op 1 (st.1+w i)
  tick 1
  if rr < cum then pure (.done (cum,i)) else pure (.yield (cum,st.2))

noncomputable def catScan {k : ℕ} (w : Vec k) (rr : ℝ) :
    List (Fin k) → ℝ × Fin k → (ℝ × Fin k) × ℕ
  | [],st => (st,0)
  | i::xs,st =>
    if rr < st.1+w i then ((st.1+w i,i),1)
    else let out := catScan w rr xs (st.1+w i,st.2); (out.1,out.2+1)

lemma exec_catStep {k : ℕ} (w : Vec k) (rr : ℝ) (i : Fin k)
    (st : ℝ × Fin k) (tape : Tape) (cur cnt : ℕ) :
    (catStep w rr i st).exec tape cur cnt =
      ((if rr < st.1+w i then .done (st.1+w i,i) else .yield (st.1+w i,st.2),cur),cnt+3) := by
  unfold catStep
  simp only [exec_bind,exec_tick,exec_op]
  by_cases h : rr < st.1+w i <;> simp [h,exec_pure,Nat.add_assoc]

lemma exec_catScan {k : ℕ} (w : Vec k) (rr : ℝ) (xs : List (Fin k))
    (st : ℝ × Fin k) (tape : Tape) (cur cnt : ℕ) :
    (forIn xs st (catStep w rr)).exec tape cur cnt =
      (((catScan w rr xs st).1,cur),cnt+3*(catScan w rr xs st).2) := by
  induction xs generalizing st cnt with
  | nil => simp [List.forIn_nil,exec_pure,catScan]
  | cons i xs ih =>
    rw [List.forIn_cons,exec_bind,exec_catStep]
    by_cases h : rr < st.1+w i
    · simp [h,exec_pure,catScan]
    · simp only [h,ite_false]
      rw [ih]
      simp [catScan,h,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

lemma catScan_steps_le {k : ℕ} (w : Vec k) (rr : ℝ) (xs : List (Fin k)) (st : ℝ × Fin k) :
    (catScan w rr xs st).2 ≤ xs.length := by
  induction xs generalizing st with
  | nil => simp [catScan]
  | cons i xs ih =>
    simp only [catScan,List.length_cons]
    split
    · omega
    · exact Nat.add_le_add_right (ih _) 1

lemma exec_sampleCat {k : ℕ} [NeZero k] (w : Vec k) (tape : Tape) (cur cnt : ℕ) :
    (sampleCat w).exec tape cur cnt =
      ((((catScan w ((tape cur).2.val * ∑ i,w i) (List.finRange k) (0,0)).1.2,cur+1),
        cnt+k+2+3*(catScan w ((tape cur).2.val * ∑ i,w i) (List.finRange k) (0,0)).2)) := by
  unfold sampleCat
  rw [exec_bind,exec_op]
  dsimp only
  rw [exec_bind]
  change (do let rr ← op 1 ((tape cur).2.val * ∑ i,w i); _).exec tape (cur+1) (cnt+k+1) = _
  rw [exec_bind,exec_op]
  dsimp only
  rw [exec_bind]
  have hh := exec_catScan w ((tape cur).2.val * ∑ i,w i) (List.finRange k) (0,0) tape (cur+1) (cnt+k+1+1)
  unfold catStep at hh
  rw [hh]
  rw [exec_pure]

lemma catScan_mem {k : ℕ} (w : Vec k) (rr : ℝ) (xs : List (Fin k))
    (st : ℝ × Fin k) (hlo : st.1 ≤ rr) (hr : rr < st.1+(xs.map w).sum) :
    (catScan w rr xs st).1.2 ∈ xs := by
  induction xs generalizing st with
  | nil =>
    simp only [List.map_nil,List.sum_nil,add_zero] at hr
    exact False.elim ((not_lt_of_ge hlo) hr)
  | cons i xs ih =>
    by_cases h : rr < st.1+w i
    · simp [catScan,h]
    · simp only [catScan,h,ite_false]
      apply List.mem_cons_of_mem
      apply ih _ (le_of_not_gt h)
      simpa only [List.map_cons,List.sum_cons,add_assoc] using hr

noncomputable def beforeWeight {k : ℕ} (w : Vec k) (xs : List (Fin k)) (j : Fin k) : ℝ :=
  ((xs.takeWhile (fun i => i≠j)).map w).sum

lemma beforeWeight_nonneg {k : ℕ} (w : Vec k) (hw : ∀ i, 0 ≤ w i)
    (xs : List (Fin k)) (j : Fin k) : 0 ≤ beforeWeight w xs j := by
  unfold beforeWeight
  exact List.sum_nonneg (by intro a ha; obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha; exact hw i)

lemma catScan_hit_iff {k : ℕ} (w : Vec k) (hw : ∀ i,0 ≤ w i) (rr : ℝ)
    (xs : List (Fin k)) (hn : xs.Nodup) (st : ℝ × Fin k)
    (hlo : st.1 ≤ rr) (hhi : rr < st.1+(xs.map w).sum) (j : Fin k) (hj : j∈xs) :
    (catScan w rr xs st).1.2=j ↔
      st.1+beforeWeight w xs j ≤ rr ∧ rr < st.1+beforeWeight w xs j+w j := by
  induction xs generalizing st with
  | nil => simp at hj
  | cons i xs ih =>
    have hnot := (List.nodup_cons.mp hn).1
    have hnod := (List.nodup_cons.mp hn).2
    by_cases hij : i=j
    · subst j
      have hb : beforeWeight w (i::xs) i=0 := by simp [beforeWeight]
      rw [hb]
      simp only [add_zero]
      by_cases h : rr < st.1+w i
      · simp [catScan,h,hlo]
      · have hm := catScan_mem w rr xs (st.1+w i,st.2) (le_of_not_gt h) (by
          simpa only [List.map_cons,List.sum_cons,add_assoc] using hhi)
        have hne : (catScan w rr xs (st.1+w i,st.2)).1.2≠i := by
          intro he
          exact hnot (he ▸ hm)
        simp [catScan,h,hne]
    · have hmem : j∈xs := (List.mem_cons.mp hj).resolve_left (Ne.symm hij)
      have hb : beforeWeight w (i::xs) j=w i+beforeWeight w xs j := by
        simp [beforeWeight,hij]
      rw [hb]
      by_cases h : rr < st.1+w i
      · have hge : st.1+w i ≤ st.1+(w i+beforeWeight w xs j) := by
          linarith [beforeWeight_nonneg w hw xs j]
        have hfalse : ¬ st.1+(w i+beforeWeight w xs j) ≤ rr := by linarith
        simp [catScan,h,hij,hfalse]
      · simp only [catScan,h,ite_false]
        have hh := ih hnod (st.1+w i,st.2) (le_of_not_gt h)
          (by simpa only [List.map_cons,List.sum_cons,add_assoc] using hhi) hmem
        simpa only [add_assoc] using hh

lemma beforeWeight_add_le {k : ℕ} (w : Vec k) (hw : ∀ i,0 ≤ w i)
    (xs : List (Fin k)) (j : Fin k) (hj : j∈xs) :
    beforeWeight w xs j+w j ≤ (xs.map w).sum := by
  induction xs with
  | nil => simp at hj
  | cons i xs ih =>
    by_cases hij : i=j
    · subst j
      simp only [beforeWeight,List.takeWhile_cons,List.map_cons,List.sum_cons]
      simp only [ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,↓reduceIte,List.map_nil,List.sum_nil,zero_add]
      have hs : 0 ≤ (xs.map w).sum := List.sum_nonneg (by
        intro a ha
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
        exact hw i)
      linarith
    · have hmem : j∈xs := (List.mem_cons.mp hj).resolve_left (Ne.symm hij)
      have hb : beforeWeight w (i::xs) j=w i+beforeWeight w xs j := by simp [beforeWeight,hij]
      rw [hb,List.map_cons,List.sum_cons]
      linarith [ih hmem]

lemma measurable_catScan {k : ℕ} (w : Vec k) (xs : List (Fin k)) (st : ℝ × Fin k) :
    Measurable (fun rr => (catScan w rr xs st).1.2) := by
  induction xs generalizing st with
  | nil => simpa [catScan] using (measurable_const : Measurable (fun _ : ℝ => st.2))
  | cons i xs ih =>
    have he : (fun rr => (catScan w rr (i::xs) st).1.2) =
        (fun rr => if rr < st.1+w i then i else (catScan w rr xs (st.1+w i,st.2)).1.2) := by
      funext rr
      by_cases h : rr < st.1+w i <;> simp [catScan,h]
    rw [he]
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const (ih _)

noncomputable def catChoice {k : ℕ} [NeZero k] (w : Vec k) (v : unitInterval) : Fin k :=
  (catScan w (v.val * ∑ i,w i) (List.finRange k) (0,0)).1.2

lemma measurable_catChoice {k : ℕ} [NeZero k] (w : Vec k) : Measurable (catChoice w) := by
  exact (measurable_catScan w (List.finRange k) (0,0)).comp (by fun_prop)

lemma catChoice_law {k : ℕ} [NeZero k] (w : Vec k) (hw : ∀ i,0 ≤ w i)
    (hW : 0 < ∑ i,w i) (j : Fin k) :
    (volume : Measure unitInterval) {v | catChoice w v=j}=ENNReal.ofReal (w j / ∑ i,w i) := by
  let W := ∑ i,w i
  let a := beforeWeight w (List.finRange k) j
  have ha : 0 ≤ a := beforeWeight_nonneg w hw _ j
  have hab : a+w j ≤ W := by
    simpa only [← List.ofFn_eq_map,List.sum_ofFn] using
      beforeWeight_add_le w hw (List.finRange k) j (List.mem_finRange j)
  have haW : a ≤ W := by linarith [hw j]
  let lo : unitInterval := ⟨a/W,⟨div_nonneg ha hW.le,(div_le_one hW).mpr haW⟩⟩
  let hi : unitInterval := ⟨(a+w j)/W,⟨div_nonneg (by linarith [hw j]) hW.le,(div_le_one hW).mpr hab⟩⟩
  have he : {v : unitInterval | catChoice w v=j} =ᵐ[volume] Set.Ico lo hi := by
    have hnull : ∀ᵐ v : unitInterval ∂volume, v≠1 := Measure.ae_ne volume 1
    filter_upwards [hnull] with v hv
    have hv1 : v.val < 1 := lt_of_le_of_ne v.property.2 (by
      intro he
      apply hv
      apply Subtype.ext
      exact he)
    have hh := catScan_hit_iff w hw (v.val*W) (List.finRange k)
      (List.nodup_finRange k) (0,0) (mul_nonneg v.property.1 hW.le)
      (by simpa only [← List.ofFn_eq_map,List.sum_ofFn,zero_add] using (mul_lt_of_lt_one_left hW hv1))
      j (List.mem_finRange j)
    apply propext
    change (catChoice w v=j) ↔ lo ≤ v ∧ v < hi
    simp only [catChoice,zero_add] at hh
    change _ ↔ a/W ≤ v.val ∧ v.val < (a+w j)/W
    rw [div_le_iff₀ hW,lt_div_iff₀ hW]
    exact hh
  rw [measure_congr he,unitInterval.volume_Ico]
  congr 1
  change (a+w j)/W-a/W=w j/W
  ring

lemma uniformSlot_map (cur : ℕ) :
    tapeLaw.map (fun tape => (tape cur).2)=(volume : Measure unitInterval) := by
  change tapeLaw.map (Prod.snd ∘ (fun tape : Tape => tape cur))=_
  rw [← Measure.map_map measurable_snd (measurable_pi_apply cur)]
  unfold tapeLaw
  rw [Measure.infinitePi_map_eval]
  simp

lemma sampleCat_law {k : ℕ} [NeZero k] (w : Vec k) (hw : ∀ i,0 ≤ w i)
    (hW : 0 < ∑ i,w i) (j : Fin k) (cur cnt : ℕ) :
    tapeLaw {tape | ((sampleCat w).exec tape cur cnt).1.1=j}=
      ENNReal.ofReal (w j / ∑ i,w i) := by
  simp_rw [exec_sampleCat]
  have hm := Measure.map_apply (μ := tapeLaw) (by fun_prop : Measurable (fun tape : Tape => (tape cur).2))
    ((measurable_catChoice w) (measurableSet_singleton j))
  rw [uniformSlot_map] at hm
  exact hm.symm.trans (catChoice_law w hw hW j)

lemma sampleCat_cursor_cost {k : ℕ} [NeZero k] (w : Vec k) (tape : Tape) (cur cnt : ℕ) :
    ((sampleCat w).exec tape cur cnt).1.2=cur+1 ∧
    ((sampleCat w).exec tape cur cnt).2 ≤ cnt+4*k+2 := by
  rw [exec_sampleCat]
  constructor
  · rfl
  · have hh := catScan_steps_le w ((tape cur).2.val * ∑ i,w i) (List.finRange k) (0,0)
    simp only [List.length_finRange] at hh
    dsimp only
    omega

end SparseSDP.TwoSided

open Matrix MeasureTheory ProbabilityTheory
namespace SparseSDP.TwoSided
lemma measurable_sphereNormalize (d : ℕ) : Measurable (@sphereNormalize d) := by
  unfold sphereNormalize l2
  fun_prop

instance sphereLaw_isProbability (d : ℕ) : IsProbabilityMeasure (sphereLaw d) := by
  unfold sphereLaw
  exact Measure.isProbabilityMeasure_map (measurable_sphereNormalize d).aemeasurable

lemma l2_eq_zero_iff {d : ℕ} (v : Vec d) : l2 v=0 ↔ v=0 := by
  unfold l2
  rw [Real.sqrt_eq_zero (Finset.sum_nonneg (fun j _ => sq_nonneg _))]
  constructor
  · intro h
    ext j
    have hj := Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ j)
    rw [h] at hj
    have hz : ‖v j‖=0 := by nlinarith [norm_nonneg (v j)]
    simpa only [norm_eq_zero,Pi.zero_apply] using hz
  · intro h
    simp [h]

lemma l2_smul {d : ℕ} (a : ℝ) (v : Vec d) : l2 (a • v)=|a| *l2 v := by
  unfold l2
  simp only [Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow]
  rw [← Finset.mul_sum,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  simp

lemma l2_sphereNormalize {d : ℕ} (v : Vec d) (hv : v≠0) : l2 (sphereNormalize v)=1 := by
  have hn : 0<l2 v := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm (mt (l2_eq_zero_iff v).mp hv))
  rw [sphereNormalize,l2_smul,abs_of_pos (one_div_pos.mpr hn),one_div_mul_cancel (ne_of_gt hn)]
instance tapeLaw_isProbability : IsProbabilityMeasure tapeLaw := by
  unfold tapeLaw
  infer_instance

lemma measurable_l2 (d : ℕ) : Measurable (@l2 ℝ _ (Fin d) _) := by
  unfold l2
  fun_prop

lemma sphereLaw_unit (d : ℕ) [NeZero d] : sphereLaw d {v | l2 v≠1}=0 := by
  haveI : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
  have hzero : (Measure.pi (fun _ : Fin d => gaussianReal 0 1)) {(0 : Vec d)}=0 := by
    simp [Measure.pi_singleton,NeZero.ne d]
  have hs : MeasurableSet {v : Vec d | l2 v≠1} :=
    (measurableSet_eq_fun (measurable_l2 d) measurable_const).compl
  rw [sphereLaw,Measure.map_apply (measurable_sphereNormalize d) hs]
  apply measure_mono_null _ hzero
  intro v hv
  change v=0
  by_contra hn
  exact hv (l2_sphereNormalize v hn)

def gaussianBlock (d cur : ℕ) (tape : Tape) : Vec d := fun i => (tape (cur+i.val)).1

lemma measurable_gaussianBlock (d cur : ℕ) : Measurable (gaussianBlock d cur) := by
  unfold gaussianBlock
  fun_prop

lemma gaussianBlock_map (d cur : ℕ) :
    tapeLaw.map (gaussianBlock d cur) = Measure.pi (fun _ : Fin d => gaussianReal 0 1) := by
  have hi : Function.Injective (fun i : Fin d => cur+i.val) := by
    intro i j hij
    apply Fin.ext
    change cur+i.val=cur+j.val at hij
    omega
  have hh := Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : ℕ => (gaussianReal 0 1).prod (volume : Measure unitInterval)) hi
  unfold gaussianBlock tapeLaw
  change (Measure.infinitePi (fun _ : ℕ => (gaussianReal 0 1).prod (volume : Measure unitInterval))).map
    ((fun b : Fin d → ℝ × unitInterval => fun i => (b i).1) ∘
      (fun tape : Tape => fun i : Fin d => tape (cur+i.val))) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop),hh,
    Measure.infinitePi_map_pi
      (fun _ : Fin d => (gaussianReal 0 1).prod (volume : Measure unitInterval))
      (fun _ => measurable_fst)]
  simp [Measure.infinitePi_eq_pi]

lemma normalized_gaussianBlock_map (d cur : ℕ) :
    tapeLaw.map (fun tape => sphereNormalize (gaussianBlock d cur tape)) = sphereLaw d := by
  change tapeLaw.map (sphereNormalize ∘ gaussianBlock d cur) = _
  rw [← Measure.map_map (measurable_sphereNormalize d) (measurable_gaussianBlock d cur),gaussianBlock_map]
  rfl

end SparseSDP.TwoSided

open Matrix MeasureTheory ProbabilityTheory
namespace SparseSDP.TwoSided
lemma sampleCoord_law {d : ℕ} [NeZero d] (x : Vec d) (hx : ∑ i,x i^2=1)
    (j : Fin d) (cur cnt : ℕ) :
    tapeLaw {tape | ((sampleCoord x).exec tape cur cnt).1.1=j}=ENNReal.ofReal (x j^2) := by
  simp only [sampleCoord,exec_bind,exec_op]
  have hh := (sampleCat_correct (fun i => x i^2) (fun i => sq_nonneg _) (by rw [hx];norm_num) cur (cnt+2*d)).2 j
  simpa only [hx,div_one] using hh

lemma sampleCoord_cursor_cost {d : ℕ} [NeZero d] (x : Vec d) (tape : Tape) (cur cnt : ℕ) :
    ((sampleCoord x).exec tape cur cnt).1.2=cur+1 ∧
    ((sampleCoord x).exec tape cur cnt).2 ≤ cnt+6*d+2 := by
  simp only [sampleCoord,exec_bind,exec_op]
  have hh := sampleCat_cursor_cost (fun i => x i^2) tape cur (cnt+2*d)
  constructor
  · exact hh.1
  · omega

lemma measurable_sampleCat_value {k : ℕ} [NeZero k] (w : Vec k) (cur cnt : ℕ) :
    Measurable (fun tape => ((sampleCat w).exec tape cur cnt).1.1) := by
  simp_rw [exec_sampleCat]
  exact (measurable_catChoice w).comp (by fun_prop)

lemma sampleCat_expectation {k : ℕ} [NeZero k] (w : Vec k) (hw : ∀ i,0 ≤ w i)
    (hW : 0 < ∑ i,w i) (f : Fin k → ℝ) (cur cnt : ℕ) :
    (∫ tape, f (((sampleCat w).exec tape cur cnt).1.1) ∂tapeLaw)=
      ∑ j, (w j / ∑ i,w i)*f j := by
  rw [← integral_map (measurable_sampleCat_value w cur cnt).aemeasurable (by fun_prop : AEStronglyMeasurable f _)]
  rw [integral_fintype (Integrable.of_finite)]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [measureReal_def,smul_eq_mul]
  rw [Measure.map_apply (measurable_sampleCat_value w cur cnt) (measurableSet_singleton j)]
  change (tapeLaw {tape | ((sampleCat w).exec tape cur cnt).1.1=j}).toReal *f j=_
  rw [(sampleCat_correct w hw hW cur cnt).2 j,ENNReal.toReal_ofReal (div_nonneg (hw j) hW.le)]
end SparseSDP.TwoSided

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator
namespace SparseSDP.TwoSided

lemma sampleCoord_expectation {d : ℕ} [NeZero d] (ψ : Vec d) (hψ : ∑ i,ψ i^2=1)
    (f : Fin d → ℝ) (cur cnt : ℕ) :
    (∫ tape, f (((sampleCoord ψ).exec tape cur cnt).1.1) ∂tapeLaw)=∑ i,ψ i^2*f i := by
  simp only [sampleCoord,exec_bind,exec_op]
  have hh := sampleCat_expectation (fun i => ψ i^2) (fun i => sq_nonneg _) (by rw [hψ];norm_num)
    f cur (cnt+2*d)
  simpa only [hψ,div_one] using hh

lemma measurable_sampleCoord {d : ℕ} [NeZero d] (ψ : Vec d) (cur cnt : ℕ) :
    Measurable (fun tape => ((sampleCoord ψ).exec tape cur cnt).1.1) := by
  simp only [sampleCoord,exec_bind,exec_op]
  exact measurable_sampleCat_value _ _ _

lemma coordinate_feedback_moments {d : ℕ} [NeZero d] (A : Mat d) (v : Vec d)
    (ω R B : ℝ) (hA : A.IsHermitian) (hω : ‖A‖ ≤ ω) (hR : 0<R) (hB : 0<B)
    (cur cnt : ℕ) :
    let ψ := sphereNormalize v
    let F := fun tape : Tape => zHat A ψ R B (((sampleCoord ψ).exec tape cur cnt).1.1)
    (∀ tape, |F tape| ≤ B) ∧ Integrable F tapeLaw ∧
    Integrable (fun tape => F tape^2) tapeLaw ∧
    (∫ tape, F tape^2 ∂tapeLaw) ≤ R^2*ω^2 ∧
    |(∫ tape, F tape ∂tapeLaw)-hs A (R • vecMulVec ψ ψ)| ≤ R^2*ω^2/B := by
  classical
  dsimp only
  let ψ := sphereNormalize v
  let F := fun tape : Tape => zHat A ψ R B (((sampleCoord ψ).exec tape cur cnt).1.1)
  have hfinite : Measurable (fun i : Fin d => zHat A ψ R B i) := measurable_of_finite _
  have hFm : Measurable F := hfinite.comp (measurable_sampleCoord ψ cur cnt)
  have hbound (tape : Tape) : |F tape| ≤ B := by
    unfold F zHat clip
    exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩
  have hFI : Integrable F tapeLaw := Integrable.of_bound hFm.aestronglyMeasurable B
    (Filter.Eventually.of_forall (by simpa only [Real.norm_eq_abs] using hbound))
  have hF2I : Integrable (fun tape => F tape^2) tapeLaw :=
    Integrable.of_bound (hFm.pow_const 2).aestronglyMeasurable (B^2)
      (Filter.Eventually.of_forall (fun tape => by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg (F tape)) (hbound tape) 2)))
  change (∀ tape, |F tape|≤B) ∧ Integrable F tapeLaw ∧
    Integrable (fun tape => F tape^2) tapeLaw ∧
    (∫ tape, F tape^2 ∂tapeLaw)≤R^2*ω^2 ∧
    |(∫ tape,F tape ∂tapeLaw)-hs A (R • vecMulVec ψ ψ)|≤R^2*ω^2/B
  refine ⟨hbound,hFI,hF2I,?_,?_⟩
  · by_cases hv : v=0
    · subst v
      simpa [F,ψ,sphereNormalize,l2,zHat,zEst,clip,le_of_lt hB] using
        (mul_nonneg (sq_nonneg R) (sq_nonneg ω))
    · have hn := l2_sphereNormalize v hv
      have hψ : ∑ i,‖ψ i‖^2=1 := by
        have hnonneg : 0≤∑ i : Fin d,‖ψ i‖^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
        have he := Real.sq_sqrt hnonneg
        change l2 ψ=1 at hn
        change (l2 ψ)^2=_ at he
        rw [hn] at he
        simpa only [one_pow] using he.symm
      have hsq : ∑ i,ψ i^2=1 := by simpa only [Real.norm_eq_abs,sq_abs] using hψ
      have he := sampleCoord_expectation ψ hsq (fun i => zHat A ψ R B i^2) cur cnt
      change (∫ tape,F tape^2 ∂tapeLaw)=_ at he
      rw [he]
      simpa only [Real.norm_eq_abs,sq_abs] using (lemma_3_2 A ψ ω R B hA hω hψ hR hB).2.1
  · by_cases hv : v=0
    · subst v
      simpa [F,ψ,sphereNormalize,l2,zHat,zEst,clip,le_of_lt hB,hs] using
        (div_nonneg (mul_nonneg (sq_nonneg R) (sq_nonneg ω)) hB.le)
    · have hn := l2_sphereNormalize v hv
      have hψ : ∑ i,‖ψ i‖^2=1 := by
        have hnonneg : 0≤∑ i : Fin d,‖ψ i‖^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
        have he := Real.sq_sqrt hnonneg
        change l2 ψ=1 at hn
        change (l2 ψ)^2=_ at he
        rw [hn] at he
        simpa only [one_pow] using he.symm
      have hsq : ∑ i,ψ i^2=1 := by simpa only [Real.norm_eq_abs,sq_abs] using hψ
      rw [show F=(fun tape => (fun i => zHat A ψ R B i)
        (((sampleCoord ψ).exec tape cur cnt).1.1)) from rfl,sampleCoord_expectation ψ hsq]
      simpa only [Real.norm_eq_abs,sq_abs,star_trivial,RCLike.ofReal_real_eq_id,id_eq] using
        (lemma_3_2 A ψ ω R B hA hω hψ hR hB).2.2

end SparseSDP.TwoSided
open SparseSDP.TwoSided
theorem solution {d : ℕ} [NeZero d] (A : Mat d) (v : Vec d)
    (ω R B : ℝ) (hA : A.IsHermitian) (hω : ‖A‖ ≤ ω) (hR : 0<R) (hB : 0<B)
    (cur cnt : ℕ) :
    let ψ := sphereNormalize v
    let F := fun tape : Tape => zHat A ψ R B (((sampleCoord ψ).exec tape cur cnt).1.1)
    (∀ tape, |F tape| ≤ B) ∧ Integrable F tapeLaw ∧
    Integrable (fun tape => F tape^2) tapeLaw ∧
    (∫ tape, F tape^2 ∂tapeLaw) ≤ R^2*ω^2 ∧
    |(∫ tape, F tape ∂tapeLaw)-hs A (R • vecMulVec ψ ψ)| ≤ R^2*ω^2/B := by
  exact SparseSDP.TwoSided.coordinate_feedback_moments A v ω R B hA hω hR hB cur cnt

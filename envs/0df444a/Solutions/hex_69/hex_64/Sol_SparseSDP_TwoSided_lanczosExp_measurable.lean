-- Prove2me | solution 1 for SparseSDP.TwoSided.lanczosExp_measurable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T16:37:48.118291+00:00
-- url     : https://prove2.me/submissions/b9f3414c-e2af-47aa-ad01-f85ec9561100

import Mathlib
import Definitions.hex_3d.hex_6c.Def_SparseSDP_TwoSided_gappedSearch
import Definitions.hex_42.hex_5d.Def_SparseSDP_TwoSided_lanczosProg
import Definitions.hex_65.hex_b4.Def_SparseSDP_TwoSided_sphereLaw

set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace SparseSDP.TwoSided.ListMeas

instance listSpace {α : Type*} [MeasurableSpace α] : MeasurableSpace (List α) :=
  MeasurableSpace.map (fun v : Σ n, Fin n → α => List.ofFn v.2) inferInstance

lemma sigma_measurable_iff {α : Type*} {β : α → Type*} {γ : Type*}
    [∀ a, MeasurableSpace (β a)] [MeasurableSpace γ] {f : (Σ a, β a) → γ} :
    Measurable f ↔ ∀ a, Measurable (fun b => f ⟨a,b⟩) := by
  constructor
  · intro hf a s hs
    exact (MeasurableSpace.measurableSet_iInf.mp (hf hs)) a
  · intro hf s hs
    exact MeasurableSpace.measurableSet_iInf.mpr (fun a => hf a hs)

lemma list_measurable_iff {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : List α → β} :
    Measurable f ↔ ∀ n, Measurable (fun v : Fin n → α => f (List.ofFn v)) := by
  change Measurable (fun v : Σ n, Fin n → α => f (List.ofFn v.2)) ↔ _
  exact sigma_measurable_iff

@[fun_prop] lemma measurable_ofFn {α : Type*} [MeasurableSpace α] (n : ℕ) :
    Measurable (@List.ofFn α n) := by
  have hm : Measurable (fun v : Σ n, Fin n → α => List.ofFn v.2) :=
    Measurable.of_le_map le_rfl
  change Measurable ((fun v : Σ n, Fin n → α => List.ofFn v.2) ∘ (Sigma.mk n))
  apply hm.comp
  intro s hs
  exact (MeasurableSpace.measurableSet_iInf.mp hs) n

@[fun_prop] lemma measurable_length {α : Type*} [MeasurableSpace α] :
    Measurable (@List.length α) := by
  apply list_measurable_iff.mpr
  intro n
  simpa only [List.length_ofFn] using (measurable_const : Measurable (fun _ : Fin n → α => n))

@[fun_prop] lemma measurable_getD {α : Type*} [MeasurableSpace α] (i : ℕ) (a : α) :
    Measurable (fun l : List α => l.getD i a) := by
  apply list_measurable_iff.mpr
  intro n
  by_cases hi : i < n
  · simpa [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi] using (measurable_pi_apply (⟨i,hi⟩ : Fin n))
  · simpa [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi] using (measurable_const : Measurable (fun _ : Fin n → α => a))

lemma ofFn_getD_length {α : Type*} (a : α) (l : List α) :
    List.ofFn (fun i : Fin l.length => l.getD i.val a) = l := by
  simpa only [List.getD_eq_get, List.ofFn_get]

/-- To check an operation on a list and auxiliary data, fix its input length. -/
lemma measurable_list_prod {α β γ : Type*} [MeasurableSpace α] [Inhabited α]
    [MeasurableSpace β] [MeasurableSpace γ] {f : List α × β → γ}
    (hf : ∀ n, Measurable (fun p : (Fin n → α) × β => f (List.ofFn p.1,p.2))) :
    Measurable f := by
  classical
  let ff : ℕ → List α × β → γ := fun n p =>
    f (List.ofFn (fun i : Fin n => p.1.getD i.val default),p.2)
  have hff (n : ℕ) : Measurable (ff n) := by
    have ht : Measurable (fun p : List α × β => fun i : Fin n => p.1.getD i.val default) :=
      measurable_pi_lambda _ (fun i => (measurable_getD i.val (default : α)).comp measurable_fst)
    exact (hf n).comp (ht.prodMk measurable_snd)
  have hp (n : ℕ) : MeasurableSet {p : List α × β | p.1.length=n} :=
    ((measurable_length.comp measurable_fst).eq_const n).setOf
  have hex (p : List α × β) : ∃ n, p.1.length=n := ⟨_,rfl⟩
  have hh := Measurable.find hff hp hex
  convert hh using 1
  ext p
  dsimp only [ff]
  have heq := Nat.find_spec (hex p)
  rw [← heq,ofFn_getD_length]

@[fun_prop] lemma measurable_singleton {α : Type*} [MeasurableSpace α] :
    Measurable (fun a : α => [a]) := by
  have heq (a : α) : [a]=List.ofFn (fun _ : Fin 1 => a) := by simp
  simp_rw [heq]
  exact (measurable_ofFn 1).comp (measurable_pi_lambda _ (fun _ => measurable_id))

lemma measurable_list_prod_right {α β γ : Type*} [MeasurableSpace α] [Inhabited α]
    [MeasurableSpace β] [MeasurableSpace γ] {f : β × List α → γ}
    (hf : ∀ n, Measurable (fun p : β × (Fin n → α) => f (p.1,List.ofFn p.2))) :
    Measurable f := by
  have hh : Measurable (fun p : List α × β => f (p.2,p.1)) := by
    apply measurable_list_prod
    intro n
    exact (hf n).comp measurable_swap
  exact hh.comp measurable_swap

@[fun_prop] lemma measurable_cons {α : Type*} [MeasurableSpace α] [Inhabited α] :
    Measurable (fun p : α × List α => p.1 :: p.2) := by
  apply measurable_list_prod_right
  intro n
  have heq (p : α × (Fin n → α)) : p.1 :: List.ofFn p.2 =
      List.ofFn (Fin.cons p.1 p.2) := by simp [List.ofFn_succ]
  simp_rw [heq]
  apply (measurable_ofFn (n+1)).comp
  apply measurable_pi_lambda
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using (measurable_fst : Measurable (fun p : α × (Fin n → α) => p.1))
  · simp only [Fin.cons_succ]
    exact (measurable_pi_apply j).comp measurable_snd

@[fun_prop] lemma measurable_append {α : Type*} [MeasurableSpace α] [Inhabited α] :
    Measurable (fun p : List α × List α => p.1 ++ p.2) := by
  apply measurable_list_prod
  intro n
  induction n with
  | zero => simpa using (measurable_snd : Measurable (fun p : (Fin 0 → α) × List α => p.2))
  | succ n ih =>
    simp only [List.ofFn_succ,List.cons_append]
    have ht : Measurable (fun p : (Fin (n+1) → α) × List α =>
        (fun i : Fin n => p.1 i.succ,p.2)) :=
      (measurable_pi_lambda _ (fun i =>
        (measurable_pi_apply i.succ).comp measurable_fst)).prodMk measurable_snd
    exact measurable_cons.comp (((measurable_pi_apply 0).comp measurable_fst).prodMk (ih.comp ht))

lemma measurable_foldl {α β : Type*} [MeasurableSpace α] [Inhabited α]
    [MeasurableSpace β] (f : β → α → β) (hf : Measurable (fun p : β × α => f p.1 p.2)) :
    Measurable (fun p : List α × β => p.1.foldl f p.2) := by
  apply measurable_list_prod
  intro n
  induction n with
  | zero => simpa using (measurable_snd : Measurable (fun p : (Fin 0 → α) × β => p.2))
  | succ n ih =>
    simp only [List.ofFn_succ,List.foldl_cons]
    have ht : Measurable (fun p : (Fin (n+1) → α) × β =>
        (fun i : Fin n => p.1 i.succ,f p.2 (p.1 0))) :=
      (measurable_pi_lambda _ (fun i => (measurable_pi_apply i.succ).comp measurable_fst)).prodMk
        (hf.comp (measurable_snd.prodMk ((measurable_pi_apply 0).comp measurable_fst)))
    exact ih.comp ht

@[fun_prop] lemma measurable_zip {α β : Type*} [MeasurableSpace α] [Inhabited α]
    [MeasurableSpace β] [Inhabited β] :
    Measurable (fun p : List α × List β => p.1.zip p.2) := by
  apply measurable_list_prod
  intro n
  apply measurable_list_prod_right
  intro m
  induction n generalizing m with
  | zero => simp only [List.ofFn_zero,List.zip_nil_left]; exact measurable_const
  | succ n ih =>
    cases m with
    | zero => simp only [List.ofFn_zero,List.zip_nil_right]; exact measurable_const
    | succ m =>
      simp only [List.ofFn_succ,List.zip_cons_cons]
      have ht : Measurable (fun p : (Fin (n+1) → α) × (Fin (m+1) → β) =>
          (fun i : Fin n => p.1 i.succ,fun j : Fin m => p.2 j.succ)) :=
        (measurable_pi_lambda _ (fun i => (measurable_pi_apply i.succ).comp measurable_fst)).prodMk
          (measurable_pi_lambda _ (fun j => (measurable_pi_apply j.succ).comp measurable_snd))
      have hh : Measurable (fun p : (Fin (n+1) → α) × (Fin (m+1) → β) =>
          (p.1 0,p.2 0)) :=
        ((measurable_pi_apply 0).comp measurable_fst).prodMk
          ((measurable_pi_apply 0).comp measurable_snd)
      exact measurable_cons.comp (hh.prodMk ((ih m).comp ht))

@[fun_prop] lemma measurable_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : α → β) (hf : Measurable f) : Measurable (List.map f) := by
  apply list_measurable_iff.mpr
  intro n
  simp only [List.map_ofFn]
  exact (measurable_ofFn n).comp (measurable_pi_lambda _ (fun i => hf.comp (measurable_pi_apply i)))

@[fun_prop] lemma measurable_sum {α : Type*} [MeasurableSpace α] [AddMonoid α]
    [MeasurableAdd₂ α] : Measurable (fun l : List α => l.sum) := by
  letI : Inhabited α := ⟨0⟩
  have hh := measurable_foldl (fun x y : α => x+y) measurable_add
  have hm := hh.comp (measurable_id.prodMk (measurable_const (a := (0:α))))
  simp only [List.sum_eq_foldl]
  exact hm

end SparseSDP.TwoSided.ListMeas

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

open Matrix
namespace SparseSDP.TwoSided
/-- A program with a fixed value and no random-tape consumption. -/
def ExecDet {α : Type} (p : Prog α) (v : α) : Prop :=
  ∀ tape cur cnt, (p.exec tape cur cnt).1=(v,cur)

lemma ExecDet.pure {α : Type} (v : α) : ExecDet (pure v) v := by
  intro tape cur cnt; rfl
lemma ExecDet.op {α : Type} (k : ℕ) (v : α) : ExecDet (op k v) v := by
  intro tape cur cnt; rfl
lemma ExecDet.tick (k : ℕ) : ExecDet (tick k) () := by
  intro tape cur cnt; rfl
lemma ExecDet.bind {α β : Type} {p : Prog α} {v : α} {q : α → Prog β} {w : β}
    (hp : ExecDet p v) (hq : ExecDet (q v) w) : ExecDet (p >>= q) w := by
  intro tape cur cnt
  rw [exec_bind]
  have hh := hp tape cur cnt
  have hr := hq tape cur (p.exec tape cur cnt).2
  simpa only [hh] using hr

lemma ExecDet.forIn {α σ : Type} (xs : List α) (step : α → σ → Prog (ForInStep σ))
    (f : σ → α → σ) (hs : ∀ a st, ExecDet (step a st) (.yield (f st a))) (st : σ) :
    ExecDet (forIn xs st step) (xs.foldl f st) := by
  induction xs generalizing st with
  | nil => simpa using ExecDet.pure st
  | cons a xs ih =>
    rw [List.forIn_cons,List.foldl_cons]
    apply ExecDet.bind (hs a st)
    exact ih _

lemma foldl_update_apply {α β : Type} [DecidableEq α] (xs : List α) (g f : α → β) (j : α) :
    (xs.foldl (fun v i => Function.update v i (f i)) g) j=if j∈xs then f j else g j := by
  induction xs generalizing g with
  | nil => simp
  | cons i xs ih =>
    rw [List.foldl_cons,ih]
    by_cases h : j∈xs
    · simp [h]
    · by_cases hij : j=i
      · subst j; simp
      · simp [h,hij,Function.update_of_ne hij]

lemma foldl_update_finRange {d : ℕ} (g f : Vec d) :
    (List.finRange d).foldl (fun v i => Function.update v i (f i)) g=f := by
  funext j
  rw [foldl_update_apply]
  simp
def foldStop {α σ : Type} (f : α → σ → ForInStep σ) : List α → σ → σ
  | [],st => st
  | a::xs,st => match f a st with | .done st' => st' | .yield st' => foldStop f xs st'

lemma ExecDet.forInStop {α σ : Type} (xs : List α) (step : α → σ → Prog (ForInStep σ))
    (f : α → σ → ForInStep σ) (hs : ∀ a st, ExecDet (step a st) (f a st)) (st : σ) :
    ExecDet (ForIn.forIn xs st step) (foldStop f xs st) := by
  induction xs generalizing st with
  | nil => exact ExecDet.pure st
  | cons a xs ih =>
    rw [List.forIn_cons]
    apply ExecDet.bind (hs a st)
    cases he : f a st with
    | done st' => simp only [foldStop,he]; exact ExecDet.pure _
    | yield st' => simp only [foldStop,he]; exact ih _

end SparseSDP.TwoSided

open MeasureTheory
namespace SparseSDP.TwoSided.ListMeas

def stopDecode {α : Type*} : α ⊕ α → ForInStep α := Sum.elim .done .yield
instance stopSpace {α : Type*} [MeasurableSpace α] : MeasurableSpace (ForInStep α) :=
  MeasurableSpace.map stopDecode inferInstance

@[fun_prop] lemma measurable_done {α : Type*} [MeasurableSpace α] :
    Measurable (@ForInStep.done α) := by
  have hh : Measurable (@stopDecode α) := Measurable.of_le_map le_rfl
  exact hh.comp measurable_inl

@[fun_prop] lemma measurable_yield {α : Type*} [MeasurableSpace α] :
    Measurable (@ForInStep.yield α) := by
  have hh : Measurable (@stopDecode α) := Measurable.of_le_map le_rfl
  exact hh.comp measurable_inr

lemma measurable_stopElim {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f g : α → β} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x : ForInStep α => match x with | .done a => f a | .yield a => g a) := by
  change Measurable (Sum.elim f g)
  exact hf.sumElim hg

lemma measurable_foldStop {α σ : Type} [MeasurableSpace σ]
    (f : α → σ → ForInStep σ) (hf : ∀ a, Measurable (f a)) (xs : List α) :
    Measurable (foldStop f xs) := by
  induction xs with
  | nil => exact measurable_id
  | cons a xs ih =>
    exact (measurable_stopElim measurable_id ih).comp (hf a)

def stopVal {α : Type*} : ForInStep α → α
  | .done a => a
  | .yield a => a
def stopDone {α : Type*} : ForInStep α → Bool
  | .done _ => true
  | .yield _ => false

@[fun_prop] lemma measurable_stopVal {α : Type*} [MeasurableSpace α] :
    Measurable (@stopVal α) := measurable_stopElim measurable_id measurable_id
@[fun_prop] lemma measurable_stopDone {α : Type*} [MeasurableSpace α] :
    Measurable (@stopDone α) := measurable_stopElim measurable_const measurable_const

lemma measurable_stopElim_param {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {f g : β × α → γ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun p : β × ForInStep α =>
      match p.2 with | .done a => f (p.1,a) | .yield a => g (p.1,a)) := by
  classical
  have hm : Measurable (fun p : β × ForInStep α => (p.1,stopVal p.2)) :=
    measurable_fst.prodMk (measurable_stopVal.comp measurable_snd)
  have hh : Measurable (fun p : β × ForInStep α =>
      if stopDone p.2=true then f (p.1,stopVal p.2) else g (p.1,stopVal p.2)) :=
    (hf.comp hm).ite
    ((measurable_stopDone.comp measurable_snd).eq_const true).setOf (hg.comp hm)
  convert hh using 1
  ext ⟨b,a⟩
  cases a <;> rfl

lemma measurable_foldStop_param {α β σ : Type} [MeasurableSpace β] [MeasurableSpace σ]
    (f : β → α → σ → ForInStep σ) (hf : ∀ a, Measurable (fun p : β × σ => f p.1 a p.2))
    (xs : List α) : Measurable (fun p : β × σ => foldStop (f p.1) xs p.2) := by
  induction xs with
  | nil => exact measurable_snd
  | cons a xs ih =>
    exact (measurable_stopElim_param measurable_snd ih).comp
      (measurable_fst.prodMk (hf a))

end SparseSDP.TwoSided.ListMeas

set_option backward.isDefEq.respectTransparency false
open Matrix MeasureTheory
open scoped Matrix.Norms.Operator
namespace SparseSDP.TwoSided
open ListMeas
instance matrixMeasurable {m n : Type*} : MeasurableSpace (Matrix m n ℝ) :=
  inferInstanceAs (MeasurableSpace (m → n → ℝ))

noncomputable def tridiagCoefficients (a b : List ℝ) : List ℝ :=
  List.ofFn (NormedSpace.exp (tridiag a b) *ᵥ (fun i => if i.val=0 then 1 else 0))

def tridiagFixed (n : ℕ) (a b : List ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i=j then a.getD i.val 0
    else if i.val+1=j.val then b.getD i.val 0
    else if j.val+1=i.val then b.getD j.val 0 else 0

lemma tridiagCoefficients_fixed (n : ℕ) (a b : List ℝ) (h : a.length=n) :
    tridiagCoefficients a b = List.ofFn
      (NormedSpace.exp (tridiagFixed n a b) *ᵥ (fun i => if i.val=0 then 1 else 0)) := by
  subst n
  rfl

lemma measurable_tridiagCoefficients :
    Measurable (fun p : List ℝ × List ℝ => tridiagCoefficients p.1 p.2) := by
  apply measurable_list_prod
  intro n
  simp_rw [tridiagCoefficients_fixed n _ _ List.length_ofFn]
  apply (measurable_ofFn n).comp
  apply measurable_pi_lambda
  intro i
  have hm : Measurable (fun p : (Fin n → ℝ) × List ℝ => tridiagFixed n (List.ofFn p.1) p.2) := by
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro j
    unfold tridiagFixed
    split_ifs
    · simp only [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos i.isLt,Option.getD_some]
      exact (measurable_pi_apply i).comp measurable_fst
    · exact (measurable_getD i.val 0).comp measurable_snd
    · exact (measurable_getD j.val 0).comp measurable_snd
    · exact measurable_const
  letI : BorelSpace (Matrix (Fin n) (Fin n) ℝ) := inferInstanceAs (BorelSpace (Fin n → Fin n → ℝ))
  have he := NormedSpace.exp_continuous.measurable.comp hm
  unfold Matrix.mulVec dotProduct
  apply Finset.measurable_sum
  intro j hj
  exact (((measurable_pi_apply j).comp (measurable_pi_apply i)).comp he).mul
    (measurable_const (a := if j.val=0 then (1:ℝ) else 0))

end SparseSDP.TwoSided

open Matrix
namespace SparseSDP.TwoSided
abbrev KrylovState (d : ℕ) := Vec d × Vec d × ℝ × List (Vec d) × List ℝ × List ℝ
noncomputable def lcPureStep {d : ℕ} (K : Mat d) (k j : ℕ) (st : KrylovState d) : ForInStep (KrylovState d) :=
  let w := (-st.2.2.1) • st.1+K *ᵥ st.2.1
  let a := st.2.1 ⬝ᵥ w
  let w' := (-a) • st.2.1+w
  let b := l2 w'
  let qs := st.2.2.2.1++[st.2.1]
  let als := st.2.2.2.2.1++[a]
  if b=0 then .done (st.1,st.2.1,st.2.2.1,qs,als,st.2.2.2.2.2)
  else if j+1<k then .yield (st.2.1,(1/b) • w',b,qs,als,st.2.2.2.2.2++[b])
  else .yield (st.1,st.2.1,st.2.2.1,qs,als,st.2.2.2.2.2)

noncomputable def lcProgStep {d : ℕ} (mv : Vec d → Prog (Vec d)) (k j : ℕ)
    (st : KrylovState d) : Prog (ForInStep (KrylovState d)) := do
  tick 1
  let Kq ← mv st.2.1
  let w ← axpy (-st.2.2.1) st.1 Kq
  let a ← dotp st.2.1 w
  let w' ← axpy (-a) st.2.1 w
  let b ← nrm w'
  tick 2
  let qs := st.2.2.2.1++[st.2.1]
  let als := st.2.2.2.2.1++[a]
  tick 1
  if b=0 then pure (.done (st.1,st.2.1,st.2.2.1,qs,als,st.2.2.2.2.2))
  else do
    tick 1
    if j+1<k then do
      tick 1
      let binv ← op 1 (1/b)
      let qNext ← scale binv w'
      pure (.yield (st.2.1,qNext,b,qs,als,st.2.2.2.2.2++[b]))
    else pure (.yield (st.1,st.2.1,st.2.2.1,qs,als,st.2.2.2.2.2))

lemma lcProgStep_det {d : ℕ} (K : Mat d) (mv : Vec d → Prog (Vec d))
    (hmv : ∀ v, ExecDet (mv v) (K *ᵥ v)) (k j : ℕ) (st : KrylovState d) :
    ExecDet (lcProgStep mv k j st) (lcPureStep K k j st) := by
  unfold lcProgStep
  apply ExecDet.bind (ExecDet.tick 1)
  apply ExecDet.bind (hmv _)
  apply ExecDet.bind (ExecDet.op _ _)
  apply ExecDet.bind (ExecDet.op _ _)
  apply ExecDet.bind (ExecDet.op _ _)
  apply ExecDet.bind (ExecDet.op _ _)
  apply ExecDet.bind (ExecDet.tick 2)
  apply ExecDet.bind (ExecDet.tick 1)
  unfold lcPureStep
  dsimp only
  split
  · rename_i hb
    try simp only [hb,↓reduceIte]
    exact ExecDet.pure _
  · rename_i hb
    try simp only [hb,↓reduceIte]
    apply ExecDet.bind (ExecDet.tick 1)
    split
    · rename_i hk
      try simp only [hk,↓reduceIte]
      apply ExecDet.bind (ExecDet.tick 1)
      apply ExecDet.bind (ExecDet.op _ _)
      apply ExecDet.bind (ExecDet.op _ _)
      exact ExecDet.pure _
    · rename_i hk
      try simp only [hk,↓reduceIte]
      exact ExecDet.pure _

noncomputable def lcCoreModel {d : ℕ} (K : Mat d) (u : Vec d) (k : ℕ) : Krylov d :=
  let st := foldStop (lcPureStep K k) (List.range k) (0,sphereNormalize u,0,[],[],[])
  ⟨st.2.2.2.1,st.2.2.2.2.1,st.2.2.2.2.2⟩

lemma lanczosCore_det {d : ℕ} (K : Mat d) (mv : Vec d → Prog (Vec d))
    (hmv : ∀ v, ExecDet (mv v) (K *ᵥ v)) (u : Vec d) (k : ℕ) :
    ExecDet (lanczosCore mv u k) (lcCoreModel K u k) := by
  unfold lanczosCore
  apply ExecDet.bind (ExecDet.op _ _)
  apply ExecDet.bind (ExecDet.op _ _)
  apply ExecDet.bind (ExecDet.op _ _)
  have hh := ExecDet.forInStop (List.range k) (lcProgStep mv k) (lcPureStep K k)
    (lcProgStep_det K mv hmv k) (0,sphereNormalize u,0,[],[],[])
  unfold lcProgStep at hh
  apply ExecDet.bind hh
  exact ExecDet.pure _
noncomputable def lcExpModel {d : ℕ} (K : Mat d) (u : Vec d) (k : ℕ) : Vec d :=
  let kr := lcCoreModel K u k
  let cs := NormedSpace.exp (tridiag kr.α kr.β) *ᵥ (fun i => if i.val=0 then 1 else 0)
  l2 u • (kr.q.zip (List.ofFn cs)).foldl (fun y p => p.2 • p.1+y) 0

lemma lanczosProg_det {d : ℕ} (K : Mat d) (mv : Vec d → Prog (Vec d))
    (hmv : ∀ v, ExecDet (mv v) (K *ᵥ v)) (u : Vec d) (k : ℕ) :
    ExecDet (lanczosProg mv u k) (lcExpModel K u k) := by
  unfold lanczosProg
  apply ExecDet.bind (lanczosCore_det K mv hmv u k)
  apply ExecDet.bind (ExecDet.op _ _)
  have hh := ExecDet.forIn
    ((lcCoreModel K u k).q.zip (List.ofFn
      (NormedSpace.exp (tridiag (lcCoreModel K u k).α (lcCoreModel K u k).β) *ᵥ
        (fun i => if i.val=0 then 1 else 0))))
    (fun p y => do tick 1; let z ← axpy p.2 p.1 y; pure (.yield z))
    (fun y p => p.2 • p.1+y) (by
      intro p y
      apply ExecDet.bind (ExecDet.tick 1)
      apply ExecDet.bind (ExecDet.op _ _)
      exact ExecDet.pure _) 0
  apply ExecDet.bind hh
  apply ExecDet.bind (ExecDet.op _ _)
  exact ExecDet.op _ _

lemma lanczosProg_value {d : ℕ} (K : Mat d) (mv : Vec d → Prog (Vec d))
    (hmv : ∀ v, ExecDet (mv v) (K *ᵥ v)) (u : Vec d) (k : ℕ) :
    ExecDet (lanczosProg mv u k) (lanczosExp K u k) := by
  have hh := lanczosProg_det K (fun v => pure (K *ᵥ v)) (fun v => ExecDet.pure _) u k
  have he : lanczosExp K u k=lcExpModel K u k := by
    exact congrArg Prod.fst (hh (fun _ => (0,0)) 0 0)
  rw [he]
  exact lanczosProg_det K mv hmv u k

lemma foldStop_size {α σ : Type} (f : α → σ → ForInStep σ) (size : σ → ℕ)
    (hs : ∀ a st, match f a st with
      | .done st' => size st' ≤ size st+1
      | .yield st' => size st' ≤ size st+1) (xs : List α) (st : σ) :
    size (foldStop f xs st) ≤ size st+xs.length := by
  induction xs generalizing st with
  | nil => simp [foldStop]
  | cons a xs ih =>
    have hh := hs a st
    cases he : f a st with
    | done st' =>
      simp only [foldStop,he,List.length_cons]
      rw [he] at hh
      omega
    | yield st' =>
      simp only [foldStop,he,List.length_cons]
      rw [he] at hh
      have hi := ih st'
      omega

lemma lcCoreModel_lengths {d : ℕ} (K : Mat d) (u : Vec d) (k : ℕ) :
    (lcCoreModel K u k).q.length ≤ k ∧ (lcCoreModel K u k).α.length ≤ k := by
  have hq := foldStop_size (lcPureStep K k) (fun st => st.2.2.2.1.length) (by
    intro j st
    unfold lcPureStep
    dsimp only
    split_ifs <;> simp only [List.length_append,List.length_singleton,Nat.le_refl]) (List.range k) (0,sphereNormalize u,0,[],[],[])
  have ha := foldStop_size (lcPureStep K k) (fun st => st.2.2.2.2.1.length) (by
    intro j st
    unfold lcPureStep
    dsimp only
    split_ifs <;> simp only [List.length_append,List.length_singleton,Nat.le_refl]) (List.range k) (0,sphereNormalize u,0,[],[],[])
  simpa [lcCoreModel] using And.intro hq ha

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

set_option maxHeartbeats 20000
open Matrix MeasureTheory
namespace SparseSDP.TwoSided
open ListMeas
attribute [fun_prop] measurable_l2 measurable_sphereNormalize

lemma measurable_lcPureStep (d k j : ℕ) :
    Measurable (fun p : Mat d × KrylovState d => lcPureStep p.1 k j p.2) := by
  classical
  let w : Mat d × KrylovState d → Vec d := fun p =>
    (-p.2.2.2.1) • p.2.1+p.1 *ᵥ p.2.2.1
  have hw : Measurable w := by
    dsimp only [w]
    unfold Matrix.mulVec dotProduct
    fun_prop
  let a : Mat d × KrylovState d → ℝ := fun p => p.2.2.1 ⬝ᵥ w p
  have ha : Measurable a := by
    dsimp only [a]
    unfold dotProduct
    fun_prop
  let ww : Mat d × KrylovState d → Vec d := fun p => (-a p) • p.2.2.1+w p
  have hww : Measurable ww := by dsimp only [ww]; fun_prop
  let b : Mat d × KrylovState d → ℝ := fun p => l2 (ww p)
  have hb : Measurable b := (measurable_l2 d).comp hww
  let qs : Mat d × KrylovState d → List (Vec d) := fun p => p.2.2.2.2.1++[p.2.2.1]
  have hqs : Measurable qs := by dsimp only [qs]; fun_prop
  let als : Mat d × KrylovState d → List ℝ := fun p => p.2.2.2.2.2.1++[a p]
  have hals : Measurable als := by dsimp only [als]; fun_prop
  change Measurable (fun p : Mat d × KrylovState d =>
    if b p=0 then ForInStep.done (p.2.1,p.2.2.1,p.2.2.2.1,qs p,als p,p.2.2.2.2.2.2)
    else if j+1<k then ForInStep.yield (p.2.2.1,(1/b p) • ww p,b p,qs p,als p,p.2.2.2.2.2.2++[b p])
    else ForInStep.yield (p.2.1,p.2.2.1,p.2.2.2.1,qs p,als p,p.2.2.2.2.2.2))
  have hkeep : Measurable (fun p : Mat d × KrylovState d =>
      (p.2.1,p.2.2.1,p.2.2.2.1,qs p,als p,p.2.2.2.2.2.2)) :=
    measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk
      (measurable_snd.snd.snd.fst.prodMk (hqs.prodMk (hals.prodMk measurable_snd.snd.snd.snd.snd.snd))))
  have hn : Measurable (fun p : Mat d × KrylovState d => (1/b p) • ww p) :=
    (measurable_const.div hb).smul hww
  have hbs : Measurable (fun p : Mat d × KrylovState d => p.2.2.2.2.2.2++[b p]) :=
    measurable_append.comp (measurable_snd.snd.snd.snd.snd.snd.prodMk (measurable_singleton.comp hb))
  have hnext : Measurable (fun p : Mat d × KrylovState d =>
      (p.2.2.1,(1/b p) • ww p,b p,qs p,als p,p.2.2.2.2.2.2++[b p])) :=
    measurable_snd.snd.fst.prodMk (hn.prodMk (hb.prodMk (hqs.prodMk (hals.prodMk hbs))))
  by_cases hj : j+1<k
  · simp only [hj,↓reduceIte]
    exact (measurable_done.comp hkeep).ite (hb.eq_const 0).setOf (measurable_yield.comp hnext)
  · simp only [hj,↓reduceIte]
    exact (measurable_done.comp hkeep).ite (hb.eq_const 0).setOf (measurable_yield.comp hkeep)

attribute [local irreducible] lcPureStep foldStop

lemma measurable_lcCore_state (d k : ℕ) :
    Measurable (fun p : Mat d × Vec d =>
      foldStop (lcPureStep p.1 k) (List.range k) (0,sphereNormalize p.2,0,[],[],[])) := by
  have hh : Measurable (fun p : Mat d × KrylovState d =>
      foldStop (lcPureStep p.1 k) (List.range k) p.2) := measurable_foldStop_param (fun (K : Mat d) j (st : KrylovState d) => lcPureStep K k j st)
    (measurable_lcPureStep d k) (List.range k)
  have ht : Measurable (fun p : Mat d × Vec d =>
      (p.1,((0 : Vec d),sphereNormalize p.2,(0 : ℝ),([] : List (Vec d)),([] : List ℝ),([] : List ℝ)))) :=
    measurable_fst.prodMk (measurable_const.prodMk
      (((measurable_sphereNormalize d).comp measurable_snd).prodMk
        (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_const)))))
  exact hh.comp ht

lemma measurable_lcCore_data (d k : ℕ) :
    Measurable (fun p : Mat d × Vec d =>
      ((lcCoreModel p.1 p.2 k).q,(lcCoreModel p.1 p.2 k).α,(lcCoreModel p.1 p.2 k).β)) := by
  have hh := measurable_lcCore_state d k
  exact hh.snd.snd.snd.fst.prodMk (hh.snd.snd.snd.snd.fst.prodMk hh.snd.snd.snd.snd.snd)

lemma measurable_lcExpModel (d k : ℕ) :
    Measurable (fun p : Mat d × Vec d => lcExpModel p.1 p.2 k) := by
  have hdata := measurable_lcCore_data d k
  have hc := measurable_tridiagCoefficients.comp hdata.snd
  have hz := measurable_zip.comp (hdata.fst.prodMk hc)
  have hf : Measurable (fun p : Vec d × (Vec d × ℝ) => p.2.2 • p.2.1+p.1) := by fun_prop
  have hsum := (measurable_foldl (fun (y : Vec d) (p : Vec d × ℝ) => p.2 • p.1+y) hf).comp
    (hz.prodMk (measurable_const (a := (0 : Vec d))))
  exact ((measurable_l2 d).comp measurable_snd).smul hsum

lemma measurable_lanczosExp (d k : ℕ) :
    Measurable (fun p : Mat d × Vec d => lanczosExp p.1 p.2 k) := by
  have heq (K : Mat d) (u : Vec d) : lanczosExp K u k=lcExpModel K u k := by
    exact congrArg Prod.fst
      (lanczosProg_det K (fun v => pure (K *ᵥ v)) (fun v => ExecDet.pure _) u k
        (fun _ => (0,0)) 0 0)
  simp_rw [heq]
  exact measurable_lcExpModel d k

end SparseSDP.TwoSided
theorem solution (d k : ℕ) :
    Measurable (fun p : (Fin d → Fin d → ℝ) × (Fin d → ℝ) =>
      SparseSDP.TwoSided.lanczosExp p.1 p.2 k) := by
  exact SparseSDP.TwoSided.measurable_lanczosExp d k

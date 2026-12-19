-- Prove2me | solution 1 for MixedEFM.lemma_4_8
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:18:33.550601+00:00
-- url     : https://prove2.me/submissions/28341d72-a3fd-49d4-a45a-a21c48f99269

import Definitions.hex_78.hex_a5.Def_MixedEFM_Algorithm4Execution

open MixedEFM
noncomputable section

variable {Agent Item : Type} [Fintype Agent] [Nonempty Agent] [DecidableEq Agent]
  [Fintype Item] [DecidableEq Item]

private def Apart (B : Finset (Finset Item)) (X Z : Finset Item) : Prop :=
  ∀ g : Item,
    (∀ S ∈ B, g ∈ S → ∀ T ∈ B, g ∈ T → S = T) ∧
    (∀ S ∈ B, g ∈ S → g ∉ X ∧ g ∉ Z) ∧ (g ∈ X → g ∉ Z)

private theorem Apart.pair {B : Finset (Finset Item)} {X Z : Finset Item} (h : Apart B X Z)
    {N : Finset (Finset Item)} (hn : N ⊆ B) : Set.PairwiseDisjoint (N : Set (Finset Item)) id := by
  intro S hS T hT ne
  exact Finset.disjoint_left.mpr fun g hg htg => ne ((h g).1 S (hn hS) hg T (hn hT) htg)

private theorem apartInit (I : Model Agent Item) :
    Apart (algorithm2Initial I).blocks ∅ (algorithm2Initial I).chores := by
  classical
  intro g
  simp only [algorithm2Initial, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.notMem_empty, not_false_eq_true]
  have h (x : Item) (hg : I.IsSubjectiveGood x) : ¬ I.IsObjectiveChore x := by
    obtain ⟨i,hi⟩ := hg
    exact fun hc => hi.not_gt (hc i)
  grind

private theorem apartMerge {I : Model Agent Item} {s t : BundleState Item}
    (hs : Apart s.blocks ∅ s.chores) (step : Algorithm2MergeStep I s t) :
    Apart t.blocks ∅ t.chores := by
  obtain ⟨i, _, hb, hc⟩ := step
  intro g
  specialize hs g
  rw [hb,hc]
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_filter]
  grind

private def Good (I : Model Agent Item) (B : Finset (Finset Item)) : Prop :=
  ∀ S ∈ B, ∃ i, 0 ≤ I.utility i S

private def UniqueInterest (I : Model Agent Item) (B : Finset (Finset Item)) : Prop :=
  ∀ S ∈ B, ∀ T ∈ B, ∀ i, 0 ≤ I.utility i S → 0 ≤ I.utility i T → S = T

private theorem afterMerge {I : Model Agent Item} {out : BundleState Item}
    (h : Relation.ReflTransGen (Algorithm2MergeStep I) (algorithm2Initial I) out) :
    Apart out.blocks ∅ out.chores ∧ Good I out.blocks ∧ (∀ c ∈ out.chores, I.IsObjectiveChore c) := by
  classical
  induction h with
  | refl =>
    refine ⟨apartInit I, ?_, fun c hc => (Finset.mem_filter.mp hc).2⟩
    intro S hS
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨i,hi⟩ := (Finset.mem_filter.mp hg).2
    exact ⟨i,by simpa [Model.utility] using hi⟩
  | @tail s t _ hstep ih =>
    refine ⟨apartMerge ih.1 hstep, ?_⟩
    obtain ⟨i,_,hb,hc⟩ := hstep
    rw [hb,hc]
    refine ⟨?_,ih.2.2⟩
    intro S hS
    rcases Finset.mem_union.mp hS with h | h
    · exact ih.2.1 _ (Finset.mem_sdiff.mp h).1
    · rw [Finset.mem_singleton.mp h]
      refine ⟨i,?_⟩
      unfold Model.utility
      rw [Finset.sum_biUnion (Apart.pair ih.1 (Finset.filter_subset _ _))]
      exact Finset.sum_nonneg fun _ hm => (Finset.mem_filter.mp hm).2

private theorem interests (I : Model Agent Item) (out : BundleState Item)
    (h : Algorithm2Output I out) : Good I out.blocks ∧ UniqueInterest I out.blocks := by
  classical
  obtain ⟨mid,hm,ht,ha,-⟩ := h
  obtain ⟨_,hg,hc⟩ := afterMerge hm
  have hu : UniqueInterest I mid.blocks := by
    intro S hS T hT i hs ht'
    exact Finset.card_le_one.mp (ht i) _ (Finset.mem_filter.mpr ⟨hS,hs⟩) _
      (Finset.mem_filter.mpr ⟨hT,ht'⟩)
  suffices Good I out.blocks ∧ UniqueInterest I out.blocks ∧ (∀ c ∈ out.chores, I.IsObjectiveChore c)
    from ⟨this.1,this.2.1⟩
  induction ha with
  | refl => exact ⟨hg,hu,hc⟩
  | @tail s t _ hstep ih =>
    obtain ⟨S,hS,c,hc',hi,hb,hz⟩ := hstep
    rw [hb,hz]
    have shrink (i : Agent) (h : 0 ≤ I.utility i (insert c S)) : 0 ≤ I.utility i S := by
      by_cases he : c ∈ S
      · simpa [he] using h
      · unfold Model.utility at *
        rw [Finset.sum_insert he] at h
        linarith [ih.2.2 c hc' i]
    refine ⟨?_,?_,fun d hd => ih.2.2 _ (Finset.mem_erase.mp hd).2⟩
    · intro T hT
      rcases Finset.mem_insert.mp hT with rfl | h
      · exact hi
      · exact ih.1 T (Finset.mem_erase.mp h).2
    · intro T hT U hU i ht' hu'
      rcases Finset.mem_insert.mp hT with rfl | hT <;>
        rcases Finset.mem_insert.mp hU with rfl | hU
      · rfl
      · obtain ⟨ne,hm'⟩ := Finset.mem_erase.mp hU
        exact (ne (ih.2.1 U hm' S hS i hu' (shrink i ht'))).elim
      · obtain ⟨ne,hm'⟩ := Finset.mem_erase.mp hT
        exact (ne (ih.2.1 T hm' S hS i ht' (shrink i hu'))).elim
      · exact ih.2.1 _ (Finset.mem_erase.mp hT).2 _ (Finset.mem_erase.mp hU).2 i ht' hu'
private theorem improve (I : Model Agent Item) (B : Finset (Finset Item))
    (hg : Good I B) (hu : UniqueInterest I B) (M : Agent → Option (Finset Item))
    (hm : ∀ i S, M i = some S → S ∈ B)
    (hinj : ∀ i j S, M i = some S → M j = some S → i = j)
    (i : Agent) (S : Finset Item) (hi : M i = some S) (hn : I.utility i S < 0) :
    ∃ σ : Equiv.Perm Agent,
      (∑ a, (M a).elim 0 (I.utility a)) < ∑ a, (M (σ.symm a)).elim 0 (I.utility a) := by
  classical
  let U := {a : Agent // (M a).isSome}
  have ht (a : U) : ∃ T, M a.val = some T := Option.isSome_iff_exists.mp a.property
  choose T hT using ht
  have best (a : U) : ∃ b, 0 ≤ I.utility b (T a) ∧ ∀ j, I.utility j (T a) ≤ I.utility b (T a) := by
    obtain ⟨b,_,hb⟩ := Finset.exists_max_image Finset.univ (fun j => I.utility j (T a))
      Finset.univ_nonempty
    obtain ⟨j,hj⟩ := hg _ (hm _ _ (hT a))
    exact ⟨b,hj.trans (hb j (Finset.mem_univ _)),fun j => hb j (Finset.mem_univ _)⟩
  choose f hf using best
  have inj : Function.Injective f := by
    intro a b e
    have teq : T a = T b := hu _ (hm _ _ (hT a)) _ (hm _ _ (hT b)) (f b)
      (e ▸ (hf a).1) (hf b).1
    exact Subtype.ext (hinj _ _ _ (hT a) (teq.symm ▸ hT b))
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (fun a : U => a.val) f
    Subtype.val_injective inj
  refine ⟨σ,?_⟩
  rw [← Equiv.sum_comp σ (fun a => (M (σ.symm a)).elim 0 (I.utility a))]
  simp only [Equiv.symm_apply_apply]
  refine Finset.sum_lt_sum ?_ ⟨i, Finset.mem_univ _,?_⟩
  · intro a _
    cases e : M a with
    | none => simp
    | some R =>
      let x : U := ⟨a,by simp [e]⟩
      have hx : T x = R := Option.some.inj ((hT x).symm.trans e)
      change I.utility a R ≤ I.utility (σ x.val) R
      rw [hσ x,← hx]
      exact (hf x).2 a
  · let x : U := ⟨i,by simp [hi]⟩
    have hx : T x = S := Option.some.inj ((hT x).symm.trans hi)
    rw [hi]
    change I.utility i S < I.utility (σ x.val) S
    rw [hσ x]
    exact hn.trans_le (hx ▸ (hf x).1)

private theorem permute (I : Model Agent Item) (Z : Finset Item) (B : Finset (Finset Item))
    (q b : ℕ) (F : RoundFlow Agent Item) (c : Agent → Item) (M : Agent → Option (Finset Item))
    (hf : F.Feasible Z B q b) (he : ∀ i, F.route i = some (c i, M i))
    (σ : Equiv.Perm Agent) :
    let G : RoundFlow Agent Item := ⟨fun i => some (c i,M (σ.symm i))⟩
    G.Feasible Z B q b ∧ G.profit I = (∑ a, I.value a (c a)) + ∑ a, (M (σ.symm a)).elim 0 (I.utility a) := by
  classical
  dsimp only
  refine ⟨⟨?_,?_,?_,?_,?_⟩, ?_⟩
  · rw [← hf.1]; simp [RoundFlow.value,he]
  · refine le_trans ?_ hf.2.1
    unfold RoundFlow.unpaired
    apply le_of_eq
    apply Finset.card_bij (fun i _ => σ.symm i)
    · simp [he]
    · exact fun _ _ _ _ e => σ.symm.injective e
    · intro j hj
      exact ⟨σ j, by simpa [he] using hj, σ.symm_apply_apply _⟩
  · intro i d T h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨(hf.2.2.1 _ _ _ (he i)).1,(hf.2.2.1 _ _ _ (he (σ.symm i))).2⟩
  · intro i j d S T hi hj
    have h : c i = c j := (Prod.mk.inj (Option.some.inj hi)).1.trans
      (Prod.mk.inj (Option.some.inj hj)).1.symm
    exact hf.2.2.2.1 i j _ _ _ (he i) (by rw [he j,h])
  · intro i j d e S hi hj
    apply σ.symm.injective
    apply hf.2.2.2.2 (σ.symm i) (σ.symm j) (c _) (c _) S
    · rw [he,(Prod.mk.inj (Option.some.inj hi)).2]
    · rw [he,(Prod.mk.inj (Option.some.inj hj)).2]
  · simp [RoundFlow.profit,Finset.sum_add_distrib]

theorem solution {Agent Item : Type} [Fintype Agent] [Nonempty Agent]
    [DecidableEq Agent] [Fintype Item] [DecidableEq Item]
    (I : Model Agent Item) (input : BundleState Item) (A : Allocation Agent Item)
    (hinput : Algorithm2Output I input)
    (E : Algorithm4Execution I input A) (hT : 0 < E.T) (i : Agent) (S : Finset Item)
    (hS : (E.rounds ⟨E.T - 1, Nat.sub_lt hT (by omega)⟩).metaGood i = some S) :
    0 ≤ I.utility i S := by
  classical
  let t : Fin E.T := ⟨E.T - 1,Nat.sub_lt hT (by omega)⟩
  have hq : E.q t = Fintype.card Agent := by
    by_cases ht : t.val = 0
    · rw [E.q_first t ht]
      have h1 : E.T = 1 := by dsimp [t] at ht; omega
      rw [h1,one_mul,Nat.sub_eq_zero_of_le E.caseI,Nat.sub_zero]
    · exact E.q_later t ht
  have hb (r : Fin E.T) : E.unattached r ⊆ input.blocks := by
    obtain ⟨r,hr⟩ := r
    induction r with
    | zero => rw [E.blocks_first _ rfl]
    | succ r ih =>
      have hr' : r < E.T := by omega
      rw [E.blocks_next ⟨r,hr'⟩ ⟨r+1,hr⟩ rfl]
      exact (Finset.filter_subset _ _).trans (ih hr')
  let F := E.flow t
  let M := (E.rounds t).metaGood
  have hf := E.feasible t
  have hall : ∀ j, (F.route j).isSome := by
    have hc : F.value = (Finset.univ : Finset Agent).card := hf.1.trans (hq.trans Finset.card_univ.symm)
    exact fun j => (Finset.card_filter_eq_iff.mp hc) j (Finset.mem_univ _)
  have hc (j : Agent) : ∃ c, F.route j = some (c, M j) := by
    have e := E.decoded t j
    change F.route j = _ at e
    cases h : (E.rounds t).chore j with
    | none => have z := hall j; simp [e,h] at z
    | some c => exact ⟨c,by simpa [h,M] using e⟩
  choose c he using hc
  have hm (a : Agent) (T : Finset Item) (ha : M a = some T) : T ∈ input.blocks :=
    hb t ((hf.2.2.1 _ _ _ (he a)).2 T ha)
  have hinj (a b : Agent) (T : Finset Item) (ha : M a = some T) (hb' : M b = some T) : a = b :=
    hf.2.2.2.2 a b (c a) (c b) T (by rw [he,ha]) (by rw [he,hb'])
  obtain ⟨hg,hu⟩ := interests I input hinput
  by_contra! hn
  obtain ⟨σ,hσ⟩ := improve I input.blocks hg hu M hm hinj i S hS hn
  have hp := permute I _ _ _ _ F c M hf he σ
  have hmax := E.maximumProfit t _ hp.1
  have hval : (E.flow t).profit I = (∑ a, I.value a (c a)) + ∑ a, (M a).elim 0 (I.utility a) := by
    change F.profit I = _
    simp [RoundFlow.profit,he,Finset.sum_add_distrib]
  rw [hp.2,hval] at hmax
  exact hσ.not_ge (le_of_add_le_add_left hmax)

-- Prove2me | solution 1 for MixedEFM.observation_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:18:34.68041+00:00
-- url     : https://prove2.me/submissions/2625d7c8-cdaa-4cc7-b725-f1b6575190bf

import Definitions.hex_36.hex_54.Def_MixedEFM_Algorithm7Output

open MixedEFM
noncomputable section

section
variable {Agent : Type} [Fintype Agent] {k : ℕ}

private theorem vle (w : Agent → Fin k → ℝ) (v : Agent → ℝ) (F : CoverMatching k Agent)
    (p : Fin k) : matchingValue w F + v (F.recipient p) ≤ V w v := by
  have hf : Finite (CoverMatching k Agent) := Finite.of_injective CoverMatching.recipient
    (by rintro ⟨a,ha⟩ ⟨b,hb⟩ h; change a = b at h; subst b; rfl)
  unfold V
  refine le_csSup ?_ ⟨F,p,rfl⟩
  apply Set.Finite.bddAbove
  refine (Set.finite_range (fun z : CoverMatching k Agent × Fin k =>
    matchingValue w z.1 + v (z.1.recipient z.2))).subset ?_
  rintro x ⟨G,q,rfl⟩
  exact ⟨(G,q),rfl⟩

private theorem switchPath (w w' : Agent → Fin k → ℝ) (q₀ : Fin k) (v : Agent → ℝ)
    (hw : ∀ a q, q ≠ q₀ → w' a q = w a q) (F G : CoverMatching k Agent)
    (p r : Fin k) (P : Fin k → Prop) (h₀ : ¬ P q₀) (hp : P p) (hr : ¬ P r)
    (h : ∀ x y, G.recipient x = F.recipient y → (P x ↔ P y)) :
    matchingValue w' F + matchingValue w G + v (F.recipient p) + v (F.recipient r) ≤
      V w' v + V w v := by
  classical
  let H : CoverMatching k Agent :=
    ⟨fun x => if P x then G.recipient x else F.recipient x, by
      intro x y e
      dsimp at e
      split_ifs at e with hx hy hy
      · exact G.injective_recipient e
      · exact (hy ((h x y e).mp hx)).elim
      · exact (hx ((h y x e.symm).mp hy)).elim
      · exact F.injective_recipient e⟩
  let K : CoverMatching k Agent :=
    ⟨fun x => if P x then F.recipient x else G.recipient x, by
      intro x y e
      dsimp at e
      split_ifs at e with hx hy hy
      · exact F.injective_recipient e
      · exact (hy ((h y x e.symm).mpr hx)).elim
      · exact (hx ((h x y e).mpr hy)).elim
      · exact G.injective_recipient e⟩
  have heq : matchingValue w' H + matchingValue w K = matchingValue w' F + matchingValue w G := by
    unfold matchingValue
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : P x
    · have hne : x ≠ q₀ := fun e => h₀ (e ▸ hx)
      simp [H,K,hx,hw _ _ hne,add_comm]
    · simp [H,K,hx]
  have h1 := vle w' v H r
  have h2 := vle w v K p
  rw [show H.recipient r = F.recipient r by simp [H,hr]] at h1
  rw [show K.recipient p = F.recipient p by simp [K,hp]] at h2
  linarith

private theorem separate (F G : CoverMatching k Agent) (p r q₀ : Fin k) (hne : p ≠ r)
    (hp : ∀ x, G.recipient x ≠ F.recipient p) (hr : ∀ x, G.recipient x ≠ F.recipient r) :
    ∃ P : Fin k → Prop, ¬ P q₀ ∧ (P p ∧ ¬ P r ∨ P r ∧ ¬ P p) ∧
      ∀ x y, G.recipient x = F.recipient y → (P x ↔ P y) := by
  let R := fun x y => G.recipient x = F.recipient y
  have stable (a : Fin k) (ha : ∀ x, ¬ R x a) (x y : Fin k) (e : R x y) :
      Relation.ReflTransGen R a x ↔ Relation.ReflTransGen R a y := by
    refine ⟨fun z => z.tail e, fun z => ?_⟩
    rcases z.cases_tail with hy | ⟨b,hb,eb⟩
    · subst y; exact (ha x e).elim
    · have : x = b := G.injective_recipient (Eq.trans e (Eq.symm eb))
      exact this.symm ▸ hb
  have hpr : ¬ Relation.ReflTransGen R p r := by
    intro z
    rcases z.cases_tail with h | ⟨b,_,e⟩
    · exact hne h.symm
    · exact hr b e
  have hrp : ¬ Relation.ReflTransGen R r p := by
    intro z
    rcases z.cases_tail with h | ⟨b,_,e⟩
    · exact hne h
    · exact hp b e
  by_cases hq : Relation.ReflTransGen R p q₀
  · refine ⟨Relation.ReflTransGen R r, ?_, Or.inr ⟨.refl,hrp⟩,stable r hr⟩
    clear hpr
    induction hq with
    | refl => exact hrp
    | tail _ e ih => exact fun z => ih ((stable r hr _ _ e).mpr z)
  · exact ⟨Relation.ReflTransGen R p, hq, Or.inl ⟨.refl,hpr⟩,stable p hp⟩

private theorem pathBound (w what : Agent → Fin k → ℝ) (q0 : Fin k) (v : Agent → ℝ)
    (F : CoverMatching k Agent) (i j : Agent)
    (hweights : ∀ a q, q ≠ q0 → what a q = w a q) (hij : i ≠ j)
    (hi : ∃ q, F.recipient q = i) (hj : ∃ q, F.recipient q = j) :
    matchingValue what F + v i + v j ≤ V what v + V w v - OPT w := by
  obtain ⟨p,rfl⟩ := hi
  obtain ⟨r,rfl⟩ := hj
  rw [le_sub_iff_add_le, add_comm _ (OPT w), ← le_sub_iff_add_le]
  apply csSup_le
  · exact ⟨_, F, rfl⟩
  rintro _ ⟨G,rfl⟩
  by_cases hp : ∃ x, G.recipient x = F.recipient p
  · obtain ⟨x,hx⟩ := hp
    have hw := vle w v G x
    rw [hx] at hw
    linarith [vle what v F r]
  by_cases hr : ∃ x, G.recipient x = F.recipient r
  · obtain ⟨x,hx⟩ := hr
    have hw := vle w v G x
    rw [hx] at hw
    linarith [vle what v F p]
  obtain ⟨P,h0,hpr,hs⟩ := separate F G p r q0 (fun e => hij (congrArg F.recipient e))
    (not_exists.mp hp) (not_exists.mp hr)
  rcases hpr with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · linarith [switchPath w what q0 v hweights F G p r P h0 h1 h2 hs]
  · linarith [switchPath w what q0 v hweights F G r p P h0 h1 h2 hs]

private theorem optle (w : Agent → Fin k → ℝ) (F : CoverMatching k Agent) :
    matchingValue w F ≤ OPT w := by
  have hf : Finite (CoverMatching k Agent) := Finite.of_injective CoverMatching.recipient
    (by rintro ⟨a,ha⟩ ⟨b,hb⟩ h; change a = b at h; subst b; rfl)
  unfold OPT
  refine le_csSup ?_ ⟨F,rfl⟩
  exact (Set.finite_range (matchingValue w)).bddAbove.mono (by rintro _ ⟨G,rfl⟩; exact ⟨G,rfl⟩)

private theorem diff (w w' : Agent → Fin k → ℝ) (p : Fin k) (F : CoverMatching k Agent)
    (h : ∀ a r, r ≠ p → w' a r = w a r) :
    matchingValue w' F - matchingValue w F = w' (F.recipient p) p - w (F.recipient p) p := by
  unfold matchingValue
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_eq_single_of_mem p (Finset.mem_univ _)
  intro x _ hx; rw [h _ x hx,sub_self]

end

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

private theorem apartAbsorb {I : Model Agent Item} {s t : BundleState Item}
    (hs : Apart s.blocks ∅ s.chores) (step : Algorithm2AbsorbStep I s t) :
    Apart t.blocks ∅ t.chores := by
  obtain ⟨S,hS,c,hc,_,hb,hz⟩ := step
  intro g
  specialize hs g
  rw [hb,hz]
  grind

private theorem apartOuter {I : Model Agent Item} {s t : RefineState Item}
    (hs : Apart s.blocks s.looseGoods s.chores) (step : Algorithm6OuterStep I s t) :
    Apart t.blocks t.looseGoods t.chores := by
  obtain ⟨a,ha,hr,-⟩ := step
  have mid : Apart a.blocks a.looseGoods a.chores := by
    intro g
    specialize hs g
    rcases ha with ⟨S,hS,i,x,hx,_,_,hb,hx',hz⟩ | ⟨_,i,c,hc,X,hX,N,hN,_,hb,hx',hz⟩
    · rw [hb,hx',hz]
      grind
    · rw [hb,hx',hz]
      have hnx : g ∈ X → g ∈ s.looseGoods := fun h => hX h
      have hnb : ∀ T ∈ N, T ∈ s.blocks := fun _ h => hN h
      clear * - hs hc hnx hnb
      simp only [subUnion, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase]
      grind
  clear ha
  induction hr with
  | refl => exact mid
  | tail _ hstep ih =>
    obtain ⟨S,hS,T,hT,_,_,hb,hx,hz⟩ := hstep
    intro g
    specialize ih g
    rw [hb,hx,hz]
    grind

private theorem apartInput (I : Model Agent Item) (D : ExpansionInput Agent Item)
    (hD : CaseIIInput I D) : Apart D.P ∅ (Finset.univ.image D.chore) := by
  obtain ⟨input,out,⟨mid,hm,_,ha,_⟩,_,_,⟨hr,_,_⟩,_,_,_,hc,hP⟩ := hD
  have hm' : Apart mid.blocks ∅ mid.chores := by
    clear * - hm
    induction hm with
    | refl => exact apartInit I
    | tail _ h ih => exact apartMerge ih h
  have hi : Apart input.blocks ∅ input.chores := by
    clear * - ha hm'
    induction ha with
    | refl => exact hm'
    | tail _ h ih => exact apartAbsorb ih h
  have hf : Apart out.blocks out.looseGoods out.chores := by
    clear * - hr hi
    induction hr with
    | refl => exact hi
    | tail _ h ih => exact apartOuter ih h
  rw [hP]
  intro g
  specialize hf g
  clear * - hf hc
  simp only [Finset.mem_union, Finset.mem_image]
  grind

variable {D : ExpansionInput Agent Item}
private def Safe (s : ExpansionState Agent Item D) : Prop :=
  (∀ q, s.attached q ⊆ D.P) ∧ s.residual ⊆ D.P ∧ ∀ q, Disjoint (s.attached q) s.residual

private theorem safeStep {s t : ExpansionState Agent Item D} (hs : Safe s)
    (p : Fin D.k) (N : Finset (Finset Item)) (hn : N ⊆ s.residual)
    (ht : t.attached = Function.update s.attached p (s.attached p ∪ N))
    (hr : t.residual = s.residual \ N) : Safe t := by
  refine ⟨?_,hr ▸ (Finset.sdiff_subset.trans hs.2.1),?_⟩
  · intro q; rw [ht]
    by_cases h : q = p
    · subst q; rw [Function.update_self]
      exact Finset.union_subset (hs.1 p) (hn.trans hs.2.1)
    · rw [Function.update_of_ne h]; exact hs.1 q
  · intro q; rw [ht,hr]
    refine Finset.disjoint_left.mpr ?_
    intro S ha hb
    obtain ⟨hb,hne⟩ := Finset.mem_sdiff.mp hb
    apply Finset.disjoint_left.mp (hs.2.2 q) _ hb
    by_cases h : q = p
    · subst q; rw [Function.update_self] at ha
      exact (Finset.mem_union.mp ha).resolve_right hne
    · rwa [Function.update_of_ne h] at ha

private theorem weight (I : Model Agent Item) (s : ExpansionState Agent Item D)
    (hd : Apart D.P ∅ (Finset.univ.image D.chore)) (hs : Safe s) (a : Agent) (q : Fin D.k) :
    s.weights I D a q = I.value a (D.chore q) + ∑ S ∈ s.attached q, I.utility a S := by
  have hn : D.chore q ∉ (s.attached q).biUnion id := by
    intro e
    obtain ⟨T,hT,hc⟩ := Finset.mem_biUnion.mp e
    exact ((hd _).2.1 _ (hs.1 q hT) hc).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  unfold ExpansionState.weights ExpansionState.bundle Model.utility
  rw [Finset.sum_insert hn,Finset.sum_biUnion (Apart.pair hd (hs.1 q))]
  rfl

private def bare (I : Model Agent Item) (s : ExpansionState Agent Item D) (q : Fin D.k) :
    Agent → Fin D.k → ℝ := fun a p => if p = q then I.value a (D.chore q) else s.weights I D a p

private def Guard (I : Model Agent Item) (s : ExpansionState Agent Item D) : Prop :=
  ∀ q, s.attached q = ∅ ∨ V (bare I s q) (s.residualValue I) ≤ OPT (s.weights I D)

private theorem rvNonneg (I : Model Agent Item) (s : ExpansionState Agent Item D) (a : Agent) :
    0 ≤ s.residualValue I a := Finset.sum_nonneg fun _ h => (Finset.mem_filter.mp h).2

private theorem rvDrop (I : Model Agent Item) (s t : ExpansionState Agent Item D)
    (N : Finset (Finset Item)) (hn : N ⊆ s.residual) (hr : t.residual = s.residual \ N)
    (a : Agent) :
    (∑ S ∈ N, I.utility a S) + t.residualValue I a ≤ s.residualValue I a ∧
      t.residualValue I a ≤ s.residualValue I a := by
  let g := fun S => max (I.utility a S) 0
  have rv (z : ExpansionState Agent Item D) : z.residualValue I a = ∑ S ∈ z.residual, g S := by
    unfold ExpansionState.residualValue ExpansionState.Rplus
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro S _
    by_cases h : 0 ≤ I.utility a S
    · simp [h,g,max_eq_left h]
    · simp [h,g,max_eq_right (le_of_not_ge h)]
  rw [rv t,rv s,hr,← Finset.sum_sdiff hn,add_comm (∑ _ ∈ N, _)]
  exact ⟨add_le_add_right (Finset.sum_le_sum fun _ _ => le_max_left _ _) _,
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => le_max_right _ _)⟩

private theorem guardStep (I : Model Agent Item) (hd : Apart D.P ∅ (Finset.univ.image D.chore))
    {s t : ExpansionState Agent Item D} (hs : Safe s) (hg : Guard I s)
    (step : ExpansionStep I D s t) : Safe t ∧ Guard I t := by
  classical
  obtain ⟨F,p,hmax,_,_,hat,hr⟩ := step
  let N := s.Rplus I (F.recipient p)
  have hn : N ⊆ s.residual := Finset.filter_subset _ _
  have ht := safeStep hs p N hn hat hr
  refine ⟨ht,?_⟩
  have same (a : Agent) (r : Fin D.k) (he : r ≠ p) : t.weights I D a r = s.weights I D a r := by
    simp only [ExpansionState.weights, ExpansionState.bundle,hat, Function.update_of_ne he]
  have gain (a : Agent) : t.weights I D a p - s.weights I D a p = ∑ S ∈ N, I.utility a S := by
    rw [weight I t hd ht, weight I s hd hs,hat,Function.update_self,
      Finset.sum_union ((hs.2.2 p).mono_right hn)]
    dsimp [N]; ring
  have hopt : V (s.weights I D) (s.residualValue I) ≤ OPT (t.weights I D) := by
    have e := (diff _ _ p F same).trans (gain (F.recipient p))
    change matchingValue (t.weights I D) F - matchingValue (s.weights I D) F =
      s.residualValue I (F.recipient p) at e
    unfold V
    apply csSup_le
    · exact ⟨_,F,p,rfl⟩
    rintro _ ⟨G,r,rfl⟩
    exact (hmax G r).trans (by linarith [optle (t.weights I D) F])
  have hbase : OPT (s.weights I D) ≤ V (s.weights I D) (s.residualValue I) := by
    unfold OPT
    apply csSup_le
    · exact ⟨_,F,rfl⟩
    rintro _ ⟨G,rfl⟩
    exact (le_add_of_nonneg_right (rvNonneg I s _)).trans (vle _ _ G p)
  intro q
  by_cases hq : q = p
  · subst q
    right
    have heq : bare I t p = bare I s p := by
      funext a r; by_cases h : r = p <;> simp [bare,h,same]
    rw [heq]
    have hle : V (bare I s p) (s.residualValue I) ≤ V (s.weights I D) (s.residualValue I) := by
      rcases hg p with he | he
      · have eq : bare I s p = s.weights I D := by
          funext a r
          by_cases h : r = p
          · subst r; simp [bare,weight I s hd hs,he]
          · simp [bare,h]
        rw [eq]
      · exact he.trans hbase
    refine le_trans ?_ (hle.trans hopt)
    unfold V
    apply csSup_le
    · exact ⟨_,F,p,rfl⟩
    rintro _ ⟨G,r,rfl⟩
    exact (add_le_add_right (rvDrop I s t N hn hr (G.recipient r)).2 _).trans
      (vle (bare I s p) (s.residualValue I) G r)
  rcases hg q with he | he
  · left; rw [hat, Function.update_of_ne hq, he]
  right
  refine le_trans ?_ hopt
  unfold V
  apply csSup_le
  · exact ⟨_,F,p,rfl⟩
  rintro _ ⟨G,r,rfl⟩
  have d := diff (bare I s q) (bare I t q) p G (by
    intro a x hx; simp only [bare, same a x hx])
  rw [show bare I t q (G.recipient p) p = _ from if_neg (Ne.symm hq),
    show bare I s q (G.recipient p) p = _ from if_neg (Ne.symm hq),gain] at d
  have hd1 := (rvDrop I s t N hn hr (G.recipient p)).1
  have hd2 := (rvDrop I s t N hn hr (G.recipient r)).2
  change _ ≤ V (s.weights I D) (s.residualValue I)
  by_cases hp : p = r
  · subst r
    linarith [vle (bare I s q) (s.residualValue I) G p]
  have hpath := pathBound (s.weights I D) (bare I s q) q (s.residualValue I) G
    (G.recipient p) (G.recipient r) (fun _ _ h => if_neg h)
    (fun h => hp (G.injective_recipient h)) ⟨p,rfl⟩ ⟨r,rfl⟩
  linarith [rvNonneg I t (G.recipient p)]

private theorem attachment (I : Model Agent Item) (D : ExpansionInput Agent Item)
    (hD : CaseIIInput I D) (s : ExpansionState Agent Item D)
    (hreach : Relation.ReflTransGen (ExpansionStep I D)
      (⟨fun _ => ∅, D.P⟩ : ExpansionState Agent Item D) s)
    (F : CoverMatching D.k Agent) (hF : IsMaximumMatching (s.weights I D) F) (q : Fin D.k) :
    0 ≤ I.utility (F.recipient q) ((s.attached q).biUnion id) := by
  have hd := apartInput I D hD
  have inv : Safe s ∧ Guard I s := by
    clear hF
    induction hreach with
    | refl =>
      refine ⟨⟨fun _ => Finset.empty_subset _, Finset.Subset.refl _, fun _ => ?_⟩,
        fun _ => Or.inl rfl⟩
      exact Finset.disjoint_empty_left _
    | tail _ step ih => exact guardStep I hd ih.1 ih.2 step
  rcases inv.2 q with h | h
  · simp [h, Model.utility]
  have hmax : OPT (s.weights I D) ≤ matchingValue (s.weights I D) F := by
    unfold OPT
    apply csSup_le
    · exact ⟨_,F,rfl⟩
    rintro _ ⟨G,rfl⟩
    exact hF G
  have eq := diff (bare I s q) (s.weights I D) q F (fun _ _ ne => (if_neg ne).symm)
  rw [weight I s hd inv.1, show bare I s q (F.recipient q) q = I.value (F.recipient q) (D.chore q)
    from if_pos rfl] at eq
  unfold Model.utility
  rw [Finset.sum_biUnion (Apart.pair hd (inv.1.1 q))]
  change 0 ≤ ∑ S ∈ s.attached q, I.utility (F.recipient q) S
  linarith [vle (bare I s q) (s.residualValue I) F q,rvNonneg I s (F.recipient q)]

theorem solution {Agent Item : Type} [Fintype Agent] [Nonempty Agent]
    [DecidableEq Agent] [Fintype Item] [DecidableEq Item]
    (I : Model Agent Item) (D : ExpansionInput Agent Item) (hD : CaseIIInput I D)
    (s : ExpansionState Agent Item D) (F : CoverMatching D.k Agent)
    (hout : Algorithm7Output I D s F) :
    ∀ q, 0 ≤ I.utility (F.recipient q) ((s.attached q).biUnion id) := by
  obtain ⟨hreach,p,hmax,_,hzero⟩ := hout
  have he : s.residualValue I (F.recipient p) = 0 := by
    simp [ExpansionState.residualValue, Finset.card_eq_zero.mp hzero]
  have hF : IsMaximumMatching (s.weights I D) F := by
    intro G
    linarith [hmax G p, rvNonneg I s (G.recipient p)]
  exact attachment I D hD s hreach F hF

-- Prove2me | solution 1 for MixedEFM.theorem_4_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:18:37.362765+00:00
-- url     : https://prove2.me/submissions/7563bb60-2c40-43e4-bd08-d8d5b0cd36c0

import Definitions.hex_36.hex_54.Def_MixedEFM_Algorithm7Output

open MixedEFM
noncomputable section

section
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
    (hd : Apart D.P ∅ (Finset.univ.image D.chore)) (s : ExpansionState Agent Item D)
    (hreach : Relation.ReflTransGen (ExpansionStep I D)
      (⟨fun _ => ∅, D.P⟩ : ExpansionState Agent Item D) s)
    (F : CoverMatching D.k Agent) (hF : IsMaximumMatching (s.weights I D) F) (q : Fin D.k) :
    0 ≤ I.utility (F.recipient q) ((s.attached q).biUnion id) := by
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

private theorem terminalExists (I : Model Agent Item) (D : ExpansionInput Agent Item)
    (hk : 0 < D.k) (hn : D.k ≤ Fintype.card Agent)
    (s : ExpansionState Agent Item D) :
    ∃ (t : ExpansionState Agent Item D) (F : CoverMatching D.k Agent),
      Relation.ReflTransGen (ExpansionStep I D) s t ∧ ExpansionTerminal I D t F := by
  classical
  let T := CoverMatching D.k Agent × Fin D.k
  have hf : Finite (CoverMatching D.k Agent) := Finite.of_injective CoverMatching.recipient
    (by rintro ⟨a,ha⟩ ⟨b,hb⟩ h; change a = b at h; subst b; rfl)
  letI : Fintype (CoverMatching D.k Agent) := Fintype.ofFinite _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin D.k) ≤ Fintype.card Agent by simpa using hn)
  let u := fun x : T => matchingValue (s.weights I D) x.1 + s.residualValue I (x.1.recipient x.2)
  let a := fun x : T => (s.Rplus I (x.1.recipient x.2)).card
  have t0 : (Finset.univ : Finset T).Nonempty :=
    ⟨(⟨e,e.injective⟩,⟨0,hk⟩),Finset.mem_univ _⟩
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image _ u t0
  obtain ⟨⟨F,p⟩,he,htie⟩ := Finset.exists_max_image (Finset.univ.filter fun x => u x = u m)
    a ⟨m,Finset.mem_filter.mpr ⟨hm,rfl⟩⟩
  have hv : u (F,p) = u m := (Finset.mem_filter.mp he).2
  have best (G : CoverMatching D.k Agent) (r : Fin D.k) : u (G,r) ≤ u (F,p) :=
    (hmax (G,r) (Finset.mem_univ _)).trans_eq hv.symm
  have tie (G : CoverMatching D.k Agent) (r : Fin D.k) (eq : u (G,r) = u (F,p)) : a (G,r) ≤ a (F,p) :=
    htie (G,r) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.trans hv⟩)
  let N := s.Rplus I (F.recipient p)
  by_cases hN : N.Nonempty
  · let t : ExpansionState Agent Item D :=
      ⟨Function.update s.attached p (s.attached p ∪ N), s.residual \ N⟩
    have hs : ExpansionStep I D s t := ⟨F,p,best,tie,hN,rfl,rfl⟩
    have hlt : t.residual.card < s.residual.card := by
      obtain ⟨A,hA⟩ := hN
      exact Finset.card_lt_card ⟨Finset.sdiff_subset,fun h =>
        (Finset.mem_sdiff.mp (h (Finset.mem_filter.mp hA).1)).2 hA⟩
    obtain ⟨z,G,hz,hg⟩ := terminalExists I D hk hn t
    exact ⟨z,G,hz.head hs,hg⟩
  · exact ⟨s,F,.refl,p,best,tie,Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hN)⟩
termination_by s.residual.card

private def Layout (s : ExpansionState Agent Item D) : Prop :=
  Safe s ∧ (∀ q r, q ≠ r → Disjoint (s.attached q) (s.attached r)) ∧
    ∀ S ∈ D.P, S ∈ s.residual ∨ ∃ q, S ∈ s.attached q

private theorem layoutReach {I : Model Agent Item} {s : ExpansionState Agent Item D}
    (hr : Relation.ReflTransGen (ExpansionStep I D)
      (⟨fun _ => ∅,D.P⟩ : ExpansionState Agent Item D) s) : Layout s := by
  induction hr with
  | refl => simp [Layout,Safe]
  | @tail a b _ step ih =>
    obtain ⟨F,p,_,_,_,hat,hres⟩ := step
    let N := a.Rplus I (F.recipient p)
    have hn : N ⊆ a.residual := Finset.filter_subset _ _
    have hdis (r : Fin D.k) : Disjoint (a.attached r) N := (ih.1.2.2 r).mono_right hn
    refine ⟨safeStep ih.1 p N hn hat hres,?_,?_⟩
    · intro q r ne
      rw [hat]
      by_cases hq : q = p
      · subst q; rw [Function.update_self,Function.update_of_ne ne.symm]
        exact Finset.disjoint_union_left.mpr ⟨ih.2.1 _ _ ne,(hdis r).symm⟩
      by_cases hx : r = p
      · subst r; rw [Function.update_of_ne hq,Function.update_self]
        exact Finset.disjoint_union_right.mpr ⟨ih.2.1 _ _ ne,hdis q⟩
      · rw [Function.update_of_ne hq, Function.update_of_ne hx]; exact ih.2.1 _ _ ne
    · intro S hS
      rcases ih.2.2 _ hS with hm | ⟨r,hr⟩
      · by_cases hx : S ∈ N
        · right; exact ⟨p,by rw [hat,Function.update_self];exact Finset.mem_union_right _ hx⟩
        · left; rw [hres]; exact Finset.mem_sdiff.mpr ⟨hm,hx⟩
      · right; refine ⟨r,?_⟩; rw [hat]
        by_cases hx : r = p
        · subst r; rw [Function.update_self]; exact Finset.mem_union_left _ hr
        · rwa [Function.update_of_ne hx]

private theorem terminalFacts (I : Model Agent Item) (s : ExpansionState Agent Item D)
    (F : CoverMatching D.k Agent) (h : ExpansionTerminal I D s F) :
    IsMaximumMatching (s.weights I D) F ∧
      ∀ q, ∀ S ∈ s.residual, I.utility (F.recipient q) S < 0 := by
  obtain ⟨p,hmax,htie,hzero⟩ := h
  have hz : s.residualValue I (F.recipient p) = 0 := by
    simp [ExpansionState.residualValue,Finset.card_eq_zero.mp hzero]
  constructor
  · intro G; linarith [hmax G p,rvNonneg I s (G.recipient p)]
  · intro q S hS
    have heq := le_antisymm (hmax F q) (by linarith [rvNonneg I s (F.recipient q)])
    have he := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ((htie F q heq).trans hzero.le))
    by_contra! hn
    have hm : S ∈ s.Rplus I (F.recipient q) := Finset.mem_filter.mpr ⟨hS,hn⟩
    rw [he] at hm
    exact Finset.notMem_empty _ hm

end

open MeasureTheory Set Filter Topology

variable {Agent : Type} [Fintype Agent] [Nonempty Agent]

private theorem compress {ι : Type} [Fintype ι] (v : ι → Agent → ℝ)
    (w : ι → ℝ) (hw : ∀ j, w j ∈ Icc (0 : ℝ) 1) :
    ∃ u : ι → ℝ, (∀ j, u j ∈ Icc (0 : ℝ) 1) ∧
      (∀ i, ∑ j, u j * v j i = ∑ j, w j * v j i) ∧
      (Finset.univ.filter fun j => 0 < u j ∧ u j < 1).card ≤ Fintype.card Agent := by
  classical
  let L := fun u : ι → ℝ => ∑ j, u j • v j
  let K := Icc (0 : ι → ℝ) 1 ∩ {u | L u = L w}
  have hK : IsCompact K := isCompact_Icc.inter_right
    (isClosed_eq (show Continuous L by unfold L; fun_prop) continuous_const)
  have hwK : w ∈ K := ⟨⟨fun j => (hw j).1,fun j => (hw j).2⟩,rfl⟩
  obtain ⟨u,hu⟩ := hK.extremePoints_nonempty ⟨w,hwK⟩
  have hb (j : ι) : u j ∈ Icc (0 : ℝ) 1 := ⟨hu.1.1.1 j,hu.1.1.2 j⟩
  have he : L u = L w := hu.1.2
  refine ⟨u,hb,fun i => ?_,?_⟩
  · simpa [L,Finset.sum_apply] using congrFun he i
  let J := Finset.univ.filter fun j => 0 < u j ∧ u j < 1
  suffices LinearIndependent ℝ (fun j : J => v j.val) by
    simpa only [Module.finrank_pi,Fintype.card_coe] using this.fintype_card_le_finrank
  by_contra hlin
  obtain ⟨c,hc,j,hj⟩ := Fintype.not_linearIndependent_iff.mp hlin
  let d := fun a => if h : a ∈ J then c ⟨a,h⟩ else 0
  have hd : L d = 0 := by
    calc
      L d = ∑ a ∈ J, d a • v a := (Finset.sum_subset (Finset.subset_univ _)
        (fun a _ ha => by simp [d,ha])).symm
      _ = ∑ a : J, c a • v a.val := by
        rw [← Finset.sum_finset_coe (fun a => d a • v a) J]
        apply Finset.sum_congr rfl
        intro a _; simp [d]
      _ = 0 := hc
  let x := fun t : ℝ => fun a => u a + t * d a
  have hx : ∀ᶠ t in 𝓝 (0:ℝ), x t ∈ K := by
    have h : ∀ᶠ t in 𝓝 (0:ℝ), ∀ a, x t a ∈ Icc (0:ℝ) 1 := by
      apply eventually_all.mpr
      intro a
      by_cases ha : a ∈ J
      · have hai := (Finset.mem_filter.mp ha).2
        have cont : ContinuousAt (fun t => x t a) 0 := by unfold x; fun_prop
        apply cont.eventually
        exact Icc_mem_nhds (by simpa [x] using hai.1) (by simpa [x] using hai.2)
      · exact Eventually.of_forall fun t => by simpa [x,d,ha] using hb a
    filter_upwards [h] with t ht
    refine ⟨⟨fun a => (ht a).1,fun a => (ht a).2⟩,?_⟩
    change L (x t) = L w
    calc
      L (x t) = L u + t • L d := by
        simp only [L,x,add_smul,mul_smul,Finset.sum_add_distrib,Finset.smul_sum]
      _ = L w := by rw [hd,smul_zero,add_zero,he]
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), x (-t) ∈ K := by
    have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.continuousAt (x := (0:ℝ))).tendsto
    exact hneg.eventually hx
  obtain ⟨t,ht,htx,htn⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    ((hx.and hn).filter_mono nhdsWithin_le_nhds)).exists
  have eq : x t = u := by
    apply hu.2 htx htn
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    ext a; simp [x]; ring
  have hz := congrFun eq j.val
  simp [x,d,j.property,ht.ne',hj] at hz

private abbrev cake := Icc (0:ℝ) 1

private def total (C : Cake Agent) (S : Set ℝ) : ℝ := ∑ i, C.utility i S

private theorem valueNN {C : Cake Agent} (hC : C.Valid) {S : Set ℝ}
    (hs : MeasurableSet S) (hsub : S ⊆ cake) (i : Agent) : 0 ≤ C.utility i S :=
  setIntegral_nonneg hs fun x hx => (hC i).2.2 _ (hsub hx)

private theorem bisect {C : Cake Agent} (hC : C.Valid) {S : Set ℝ}
    (hs : MeasurableSet S) (hsub : S ⊆ cake) :
    ∃ R : Bool → Set ℝ, (∀ b, MeasurableSet (R b) ∧ R b ⊆ S ∧ total C (R b) = total C S / 2) ∧
      Disjoint (R false) (R true) ∧ ∀ i, C.utility i (R false) + C.utility i (R true) = C.utility i S := by
  let f := fun x => total C (Icc 0 x ∩ S)
  have cont : ContinuousOn f cake := by
    unfold f total
    apply continuousOn_finsetSum
    intro i _
    have hi : IntegrableOn (S.indicator (C.density i)) cake := (hC i).2.1.indicator hs
    simpa only [Cake.utility, setIntegral_indicator hs] using
      intervalIntegral.continuousOn_primitive_Icc hi
  have nn : 0 ≤ total C S := Finset.sum_nonneg fun i _ => valueNN hC hs hsub i
  have h0 : f 0 = 0 := by
    unfold f total
    apply Finset.sum_eq_zero
    intro i _
    apply setIntegral_measure_zero
    exact measure_mono_null inter_subset_left (by simp)
  have h1 : f 1 = total C S := by simp only [f,inter_eq_self_of_subset_right hsub]
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) cont
    (show total C S / 2 ∈ Icc (f 0) (f 1) by rw [h0,h1]; constructor <;> linarith)
  let A := Icc 0 x ∩ S
  have hm : MeasurableSet A := measurableSet_Icc.inter hs
  have ha : A ⊆ S := inter_subset_right
  have he (i : Agent) : C.utility i (S \ A) = C.utility i S - C.utility i A :=
    setIntegral_sdiff hm ((hC i).2.1.mono_set hsub) ha
  change total C A = total C S / 2 at hx
  refine ⟨fun b => if b then S \ A else A,?_,?_,?_⟩
  · rintro (_ | _)
    · exact ⟨hm,ha,hx⟩
    · refine ⟨hs.diff hm,sdiff_subset,?_⟩
      change total C (S \ A) = _
      unfold total at *
      simp_rw [he,Finset.sum_sub_distrib]; linarith
  · exact disjoint_sdiff_right
  · intro i; simp [he]

private def Ready (C : Cake Agent) (S : Set ℝ) (goal : Agent → ℝ) (e : ℝ) (Y : Set ℝ) : Prop :=
  MeasurableSet Y ∧ Y ⊆ S ∧
  ∃ (ι : Type) (_ : Fintype ι) (R : ι → Set ℝ) (w : ι → ℝ),
    Fintype.card ι ≤ Fintype.card Agent ∧
    (∀ j, MeasurableSet (R j) ∧ R j ⊆ S ∧ Disjoint Y (R j) ∧ total C (R j) ≤ e) ∧
    (∀ a b, a ≠ b → Disjoint (R a) (R b)) ∧
    (∀ j, w j ∈ Icc (0:ℝ) 1) ∧
    ∀ i, C.utility i Y + ∑ j, w j * C.utility i (R j) = goal i

private theorem compressCells {C : Cake Agent} (hC : C.Valid) {S Y : Set ℝ} {goal : Agent → ℝ}
    {e : ℝ} (hs : S ⊆ cake) (hy : MeasurableSet Y) (hys : Y ⊆ S)
    {ι : Type} [Fintype ι] (R : ι → Set ℝ) (w : ι → ℝ)
    (hR : ∀ j, MeasurableSet (R j) ∧ R j ⊆ S ∧ Disjoint Y (R j) ∧ total C (R j) ≤ e)
    (hd : ∀ a b, a ≠ b → Disjoint (R a) (R b)) (hw : ∀ j, w j ∈ Icc (0:ℝ) 1)
    (heq : ∀ i, C.utility i Y + ∑ j, w j * C.utility i (R j) = goal i) :
    ∃ Z, Y ⊆ Z ∧ Ready C S goal e Z := by
  classical
  obtain ⟨u,hu,he,hcard⟩ := compress (fun j i => C.utility i (R j)) w hw
  let A := Finset.univ.filter fun j => u j = 1
  let B := Finset.univ.filter fun j => 0 < u j ∧ u j < 1
  let T := ⋃ j : A, R j.val
  have ht : MeasurableSet T := MeasurableSet.iUnion fun j => (hR _).1
  have hts : T ⊆ S := iUnion_subset fun j => (hR _).2.1
  have hyt : Disjoint Y T := disjoint_iUnion_right.mpr fun j => (hR _).2.2.1
  refine ⟨Y ∪ T, subset_union_left, hy.union ht, union_subset hys hts,
    B, inferInstance, fun j => R j.val, fun j => u j.val, ?_,?_,?_,fun j => hu _,?_⟩
  · rw [Fintype.card_coe]; exact hcard
  · intro j
    refine ⟨(hR _).1,(hR _).2.1, disjoint_union_left.mpr ⟨(hR _).2.2.1,?_⟩,(hR _).2.2.2⟩
    apply disjoint_iUnion_left.mpr
    intro a
    apply hd
    intro h
    have h1 : u a.val = 1 := (Finset.mem_filter.mp a.property).2
    have h2 : u j.val < 1 := (Finset.mem_filter.mp j.property).2.2
    exact h2.ne (h ▸ h1)
  · exact fun a b ne => hd _ _ (fun h => ne (Subtype.ext h))
  · intro i
    have add : C.utility i (Y ∪ T) = C.utility i Y + C.utility i T :=
      setIntegral_union hyt ht ((hC i).2.1.mono_set (hys.trans hs))
        ((hC i).2.1.mono_set (hts.trans hs))
    have exactT : C.utility i T = ∑ j ∈ A, C.utility i (R j) := by
      rw [← Finset.sum_finset_coe (fun j => C.utility i (R j)) A]
      apply integral_iUnion_fintype (fun j => (hR j.val).1)
        (fun a b ne => hd _ _ (fun h => ne (Subtype.ext h)))
        (fun j => (hC i).2.1.mono_set ((hR j.val).2.1.trans hs))
    have split : (∑ j ∈ A, C.utility i (R j)) + (∑ j ∈ B, u j * C.utility i (R j)) =
        ∑ j, u j * C.utility i (R j) := by
      unfold A B
      rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      obtain ⟨h0,h1⟩ := hu j
      rcases h0.eq_or_lt with h | h
      · simp [← h]
      rcases h1.eq_or_lt with h' | h'
      · simp [h']
      · simp [h,h',h'.ne]
    rw [add,exactT,add_assoc,← heq i,← he i,← split]
    exact congrArg (fun x => C.utility i Y + ((∑ j ∈ A, C.utility i (R j)) + x))
      (Finset.sum_finset_coe (fun j => u j * C.utility i (R j)) B)

private theorem refineCells {C : Cake Agent} (hC : C.Valid) {S Y : Set ℝ} {goal : Agent → ℝ}
    {e : ℝ} (hs : S ⊆ cake) (hy : Ready C S goal e Y) :
    ∃ Z, Y ⊆ Z ∧ Ready C S goal (e / 2) Z := by
  obtain ⟨hy,hys,ι,inst,R,w,_,hR,hd,hw,he⟩ := hy
  have h (j : ι) := bisect hC (hR j).1 ((hR j).2.1.trans hs)
  choose T hT using h
  refine compressCells hC hs hy hys (fun a : ι × Bool => T a.1 a.2) (fun a => w a.1)
    ?_ ?_ (fun a => hw a.1) ?_
  · rintro ⟨j,b⟩
    obtain ⟨hm,hsub,hval⟩ := (hT j).1 b
    exact ⟨hm,hsub.trans (hR j).2.1,(hR j).2.2.1.mono_right hsub,
      hval.trans_le (by linarith [(hR j).2.2.2])⟩
  · rintro ⟨j,b⟩ ⟨k,c⟩ ne
    by_cases h : j = k
    · subst k
      cases b <;> cases c
      · exact (ne rfl).elim
      · exact (hT j).2.1
      · exact (hT j).2.1.symm
      · exact (ne rfl).elim
    · exact (hd j k h).mono ((hT j).1 b).2.1 ((hT k).1 c).2.1
  · intro i
    rw [← he i, Fintype.sum_prod_type]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Fintype.sum_bool]
    dsimp only
    rw [add_comm,← mul_add,(hT j).2.2 i]

private theorem readyBound {C : Cake Agent} (hC : C.Valid) {S Y : Set ℝ} {goal : Agent → ℝ}
    {e : ℝ} (hs : S ⊆ cake) (hn : 0 ≤ e) (hy : Ready C S goal e Y) (i : Agent) :
    goal i - Fintype.card Agent * e ≤ C.utility i Y ∧ C.utility i Y ≤ goal i := by
  obtain ⟨_,_,ι,inst,R,w,hcard,hR,_,hw,he⟩ := hy
  have hnn (j : ι) (a : Agent) : 0 ≤ C.utility a (R j) :=
    valueNN hC (hR j).1 ((hR j).2.1.trans hs) a
  have bound (j : ι) : C.utility i (R j) ≤ e :=
    (Finset.single_le_sum (fun a _ => hnn j a) (Finset.mem_univ i)).trans (hR j).2.2.2
  have up : (∑ j, w j * C.utility i (R j)) ≤ Fintype.card Agent * e := by
    calc
      _ ≤ ∑ _ : ι, e := Finset.sum_le_sum fun j _ =>
        (mul_le_of_le_one_left (hnn j i) (hw j).2).trans (bound j)
      _ = (Fintype.card ι : ℝ) * e := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hn
  have low : 0 ≤ ∑ j, w j * C.utility i (R j) := Finset.sum_nonneg fun j _ =>
    mul_nonneg (hw j).1 (hnn j i)
  constructor <;> linarith [he i]

private theorem proportional {C : Cake Agent} (hC : C.Valid) {S : Set ℝ}
    (hm : MeasurableSet S) (hs : S ⊆ cake) (p : ℝ) (hp : p ∈ Icc (0:ℝ) 1) :
    ∃ Y : Set ℝ, MeasurableSet Y ∧ Y ⊆ S ∧ ∀ i, C.utility i Y = p * C.utility i S := by
  classical
  let goal := fun i => p * C.utility i S
  let e := fun n : ℕ => total C S * (1/2:ℝ)^n
  let P := fun (n : ℕ) (Y : Set ℝ) => Ready C S goal (e n) Y
  have start : P 0 ∅ := by
    refine ⟨MeasurableSet.empty,empty_subset _,Unit,inferInstance,fun _ => S,fun _ => p,
      ?_,?_,?_,fun _ => hp,?_⟩
    · rw [Fintype.card_unit]; exact Fintype.card_pos
    · exact fun _ => ⟨hm,Subset.rfl,by simp,by simp [e]⟩
    · exact fun _ _ h => (h (Subsingleton.elim _ _)).elim
    · intro i; simp [Cake.utility,goal]
  have step (n : ℕ) (y : {Y // P n Y}) : ∃ z : {Z // P (n+1) Z}, y.val ⊆ z.val := by
    obtain ⟨Z,hz,h⟩ := refineCells hC hs y.property
    exact ⟨⟨Z,by simpa only [P,e,pow_succ,div_eq_mul_inv,one_mul,mul_assoc] using h⟩,hz⟩
  choose next hnext using step
  let seq : (n : ℕ) → {Y // P n Y} := Nat.rec ⟨∅,start⟩ next
  let Y := fun n => (seq n).val
  have hy (n : ℕ) : Ready C S goal (e n) (Y n) := (seq n).property
  have mono : Monotone Y := monotone_nat_of_le_succ fun n => hnext n (seq n)
  have sub : (⋃ n, Y n) ⊆ S := iUnion_subset fun n => (hy n).2.1
  refine ⟨⋃ n, Y n,MeasurableSet.iUnion fun n => (hy n).1,sub,?_⟩
  intro i
  have ht := tendsto_setIntegral_of_monotone (fun n => (hy n).1) mono
    ((hC i).2.1.mono_set (sub.trans hs))
  have nonneg : 0 ≤ total C S := Finset.sum_nonneg fun j _ => valueNN hC hm hs j
  have b (n : ℕ) := readyBound hC hs (show 0 ≤ e n by unfold e; positivity) (hy n) i
  have te : Tendsto e atTop (𝓝 0) := by
    simpa [e] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul (total C S)
  have tl : Tendsto (fun n => goal i - Fintype.card Agent * e n) atTop (𝓝 (goal i)) := by
    simpa using (tendsto_const_nhds (x := goal i)).sub (te.const_mul (Fintype.card Agent : ℝ))
  exact tendsto_nhds_unique ht (tendsto_of_tendsto_of_tendsto_of_le_of_le tl tendsto_const_nhds
    (fun n => (b n).1) (fun n => (b n).2))

variable [DecidableEq Agent]

private theorem partition {C : Cake Agent} (hC : C.Valid) (p : Agent → ℝ) (A : Finset Agent)
    (hne : A.Nonempty) (hp : ∀ j ∈ A, 0 ≤ p j) (R : Set ℝ) (hm : MeasurableSet R) (hs : R ⊆ cake)
    (he : ∀ i, C.utility i R = (∑ j ∈ A, p j) * C.utility i cake) :
    ∃ Y : Agent → Set ℝ, (∀ i, MeasurableSet (Y i)) ∧ (∀ i, Y i ⊆ R) ∧
      (∀ i j, i ≠ j → Disjoint (Y i) (Y j)) ∧ (⋃ i, Y i) = R ∧
      (∀ i, i ∉ A → Y i = ∅) ∧ ∀ i j, j ∈ A → C.utility i (Y j) = p j * C.utility i cake := by
  classical
  induction A using Finset.induction_on generalizing R with
  | empty => simp at hne
  | @insert a A ha ih =>
    have pa := hp a (Finset.mem_insert_self _ _)
    have hpa : ∀ j ∈ A, 0 ≤ p j := fun j hj => hp j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert ha] at he
    by_cases hn : A.Nonempty
    · let d := p a + ∑ j ∈ A, p j
      have hd : p a ≤ d := le_add_of_nonneg_right (Finset.sum_nonneg hpa)
      have hd0 := pa.trans hd
      have hr : p a / d ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg pa hd0,div_le_one_of_le₀ hd hd0⟩
      obtain ⟨Z,hzm,hzs,hz⟩ := proportional hC hm hs _ hr
      have hzval (i : Agent) : C.utility i Z = p a * C.utility i cake := by
        rw [hz,he]
        change p a / d * (d * _) = _
        rw [← mul_assoc]
        by_cases hd' : d = 0
        · have hpa' : p a = 0 := by linarith
          simp [hpa']
        · rw [div_mul_cancel₀ _ hd']
      have hrem (i : Agent) : C.utility i (R \ Z) = (∑ j ∈ A, p j) * C.utility i cake := by
        rw [show C.utility i (R \ Z) = C.utility i R - C.utility i Z from
          setIntegral_sdiff hzm ((hC i).2.1.mono_set hs) hzs,he,hzval]
        ring
      obtain ⟨Y,hY,hsub,hdis,hcov,hout,hval⟩ := ih hn hpa (R \ Z) (hm.diff hzm)
        (sdiff_subset.trans hs) hrem
      refine ⟨Function.update Y a Z,?_,?_,?_,?_,?_,?_⟩
      · intro i; by_cases h : i = a
        · subst i; simpa using hzm
        · simpa [h] using hY i
      · intro i; by_cases h : i = a
        · subst i; simpa using hzs
        · simpa [h] using (hsub i).trans sdiff_subset
      · intro i j ne
        by_cases hi : i = a
        · subst i; rw [Function.update_self,Function.update_of_ne ne.symm]
          exact disjoint_sdiff_right.mono_right (hsub j)
        by_cases hj : j = a
        · subst j; rw [Function.update_of_ne hi,Function.update_self]
          exact disjoint_sdiff_right.symm.mono_left (hsub i)
        · simpa [hi,hj] using hdis i j ne
      · ext x
        rw [mem_iUnion]
        constructor
        · rintro ⟨i,hx⟩
          by_cases hi : i = a
          · subst i; rw [Function.update_self] at hx; exact hzs hx
          · rw [Function.update_of_ne hi] at hx; exact (hsub i hx).1
        · intro hx
          by_cases h : x ∈ Z
          · exact ⟨a,by simpa using h⟩
          · have hx' : x ∈ ⋃ i, Y i := hcov.symm ▸ (show x ∈ R \ Z from ⟨hx,h⟩)
            obtain ⟨i,hi⟩ := mem_iUnion.mp hx'
            have hne : i ≠ a := by intro e; subst i; simp [hout a ha] at hi
            exact ⟨i,by simpa [hne] using hi⟩
      · intro i hi
        simp only [Finset.mem_insert,not_or] at hi
        simp [hi.1,hout i hi.2]
      · intro i j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simpa using hzval i
        · have h : j ≠ a := fun e => ha (e ▸ hj)
          simpa [h] using hval i j hj
    · have heA := Finset.not_nonempty_iff_eq_empty.mp hn
      subst A
      refine ⟨fun i => if i = a then R else ∅,?_,?_,?_,?_,?_,?_⟩
      · intro i; by_cases h : i = a <;> simp [h,hm]
      · intro i; by_cases h : i = a <;> simp [h]
      · intro i j hij; dsimp only; split_ifs <;> simp <;> grind
      · ext x; simp
      · intro i hi; simp at hi; simp [hi]
      · intro i j hj; simp at hj; subst j; simpa using he i

variable {Item : Type} [Fintype Item] [DecidableEq Item]

private theorem clip (B : Finset Agent) (hne : B.Nonempty) (p : Agent → ℝ)
    (hp : ∀ i, 0 ≤ p i) : ∃ t : ℝ, ∑ i ∈ B, max (p i - t) 0 = 1 := by
  let f := fun t : ℝ => ∑ i ∈ B, max (p i - t) 0
  obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image B p hne
  have cont : Continuous f := by unfold f; fun_prop
  have lo : 1 ≤ f (-1) := by
    have h : max (p b - -1) 0 ≤ f (-1) := Finset.single_le_sum
      (f := fun i => max (p i - -1) 0) (fun _ _ => le_max_right _ _) hb
    exact le_trans ((show 1 ≤ p b - -1 by linarith [hp b]).trans (le_max_left _ _)) h
  have hi : f (p b) = 0 := Finset.sum_eq_zero fun i hi =>
    max_eq_right (sub_nonpos.mpr (hmax i hi))
  obtain ⟨t,_,h⟩ := intermediate_value_Icc' (show -1 ≤ p b by linarith [hp b]) cont.continuousOn
    (show 1 ∈ Icc (f (p b)) (f (-1)) from ⟨by rw [hi];norm_num,lo⟩)
  exact ⟨t,h⟩

private theorem extendItems (I : Model Agent Item) (C : Cake Agent) (A : Allocation Agent Item)
    (hC : C.Valid) (hEF1 : Fairness.EF1 I A) (p : Agent → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hfree : ∀ i j, 0 < C.utility i cake →
      I.utility i (A.bundle i) + C.utility i cake * p i ≥
      I.utility i (A.bundle j) + C.utility i cake * p j) :
    ∃ X : MixedAllocation Agent Item, X.items = A ∧ Fairness.EFM I C X := by
  let P := Finset.univ.filter fun i => 0 < C.utility i cake
  let B := if P.Nonempty then P else Finset.univ
  have hne : B.Nonempty := by unfold B; split; assumption; exact Finset.univ_nonempty
  obtain ⟨t,ht⟩ := clip B hne p hp
  let q := fun i => max (p i - t) 0
  obtain ⟨Y,hm,hs,hd,hcov,hout,hval⟩ := partition hC q B hne
    (fun _ _ => le_max_right _ _) cake measurableSet_Icc Subset.rfl
    (fun i => by change _ = (∑ j ∈ B, max (p j - t) 0) * _; rw [ht,one_mul])
  refine ⟨⟨A,Y,hm,hs,hd,hcov⟩,rfl,?_⟩
  intro i j
  by_cases hz : C.utility i (Y j) = 0
  · rcases hEF1 i j with h | h
    · left
      change I.utility i (A.bundle i) + C.utility i (Y i) ≥ I.utility i (A.bundle j) + C.utility i (Y j)
      linarith [valueNN hC (hm i) (hs i) i]
    · exact Or.inr ⟨hz,h⟩
  have hj : j ∈ B := by
    by_contra nh; exact hz (by simp [hout j nh,Cake.utility])
  have cn : 0 ≤ C.utility i cake := valueNN hC measurableSet_Icc Subset.rfl i
  have cp : 0 < C.utility i cake := cn.lt_of_ne fun h => hz (by rw [hval i j hj,← h,mul_zero])
  have hi : i ∈ B := by
    have h : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, cp⟩
    simpa [B,show P.Nonempty from ⟨i,h⟩] using h
  have hq : q j = p j - t := by
    unfold q
    apply max_eq_left
    by_contra! h
    exact hz (by rw [hval i j hj,show q j = 0 from max_eq_right h.le,zero_mul])
  left
  change I.utility i (A.bundle i) + C.utility i (Y i) ≥ I.utility i (A.bundle j) + C.utility i (Y j)
  rw [hval i i hi,hval i j hj,hq]
  linarith [hfree i j cp,mul_le_mul_of_nonneg_right (show p i - t ≤ q i from le_max_left _ _) cn]

private def gain (d : Agent → Agent → ℝ) (i : Agent) : List Agent → ℝ
  | [] => 0
  | j :: l => d i j + gain d j l

private theorem gainSplit (d : Agent → Agent → ℝ) (i j : Agent) (l t : List Agent) :
    gain d i (l ++ j :: t) = gain d i (l ++ [j]) + gain d j t := by
  induction l generalizing i with
  | nil => simp [gain]
  | cons a l ih => simp [gain,ih,add_assoc]

private theorem gainCycle (d : Agent → Agent → ℝ) (hz : ∀ i, d i i = 0)
    (i : Agent) (l : List Agent) (hl : (i :: l).Nodup) :
    ∃ σ : Equiv.Perm Agent, σ i = l.headD i ∧ (∀ a, a ∉ i :: l → σ a = a) ∧
      ∑ a, d a (σ a) = gain d i (l ++ [i]) := by
  induction l with
  | nil => exact ⟨Equiv.refl _, rfl, fun _ _ => rfl,by simp [gain,hz]⟩
  | cons j l ih =>
    have h := List.nodup_cons.mp hl
    have hij : i ≠ j := fun e => h.1 (e ▸ List.mem_cons_self)
    have ht := List.nodup_cons.mp h.2
    obtain ⟨σ,hσ,hfix,hsum⟩ := ih (List.nodup_cons.mpr
      ⟨fun e => h.1 (List.mem_cons_of_mem _ e), ht.2⟩)
    have hj : σ j = j := hfix j (by simp [hij.symm,ht.1])
    let τ := (Equiv.swap i j).trans σ
    refine ⟨τ,by simp [τ,hj],?_,?_⟩
    · intro a ha
      simp at ha
      rw [show τ a = σ a by simp [τ,Equiv.swap_apply_of_ne_of_ne ha.1 ha.2.1]]
      exact hfix a (by simp [ha])
    · have hd : (∑ a, d a (τ a)) - (∑ a, d a (σ a)) =
          d i j - d i (l.headD i) + d j (l.headD i) := by
        rw [← Finset.sum_sub_distrib]
        have hsub : ({i,j} : Finset Agent) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub]
        · simp [hij,τ,hσ,hj,hz]; ring
        · intro a _ ha
          simp at ha
          simp [τ,Equiv.swap_apply_of_ne_of_ne ha.1 ha.2]
      rw [hsum] at hd
      cases l <;> simp [gain] at hd ⊢ <;> linarith

private theorem prices (u : Agent → Agent → ℝ)
    (hopt : ∀ σ : Equiv.Perm Agent, ∑ i, u i (σ i) ≤ ∑ i, u i i) :
    ∃ p : Agent → ℝ, (∀ i, 0 ≤ p i) ∧ ∀ i j, u i i + p i ≥ u i j + p j := by
  classical
  let d := fun i j => u i j - u i i
  have cycle (i : Agent) (l : List Agent) (h : (i :: l).Nodup) : gain d i (l ++ [i]) ≤ 0 := by
    obtain ⟨σ,_,_,he⟩ := gainCycle d (by simp [d]) i l h
    rw [← he]
    unfold d
    rw [Finset.sum_sub_distrib]
    exact sub_nonpos.mpr (hopt σ)
  have best (i : Agent) : ∃ l : List Agent, (i :: l).Nodup ∧
      ∀ t : List Agent, (i :: t).Nodup → gain d i t ≤ gain d i l := by
    let L := Finset.univ.filter fun l : {l : List Agent // l.Nodup} => i ∉ l.val
    obtain ⟨l,hl,hmax⟩ := Finset.exists_max_image L (fun t => gain d i t.val)
      ⟨⟨[],by simp⟩,by simp [L]⟩
    refine ⟨l.val,List.nodup_cons.mpr ⟨(Finset.mem_filter.mp hl).2,l.property⟩,?_⟩
    intro t ht
    exact hmax ⟨t, (List.nodup_cons.mp ht).2⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(List.nodup_cons.mp ht).1⟩)
  choose l hl hbest using best
  refine ⟨fun i => gain d i (l i), fun i => hbest i [] (by simp), ?_⟩
  intro i j
  have h : gain d i (j :: l j) ≤ gain d i (l i) := by
    by_cases hmem : i ∈ j :: l j
    · obtain ⟨s,t,he⟩ := List.append_of_mem hmem
      have hn := hl j
      rw [he,List.nodup_append] at hn
      have hi : i ∉ s := fun h => hn.2.2 i h i List.mem_cons_self rfl
      rw [he,gainSplit]
      exact add_le_of_nonpos_of_le (cycle i s (List.nodup_cons.mpr ⟨hi,hn.1⟩)) (hbest i t hn.2.1)
    · exact hbest i _ (List.nodup_cons.mpr ⟨hmem,hl j⟩)
  simp only [gain,d] at h ⊢
  linarith

private def region (Z : Finset Item) (P : Finset (Finset Item)) := Z ∪ P.biUnion id

private def Plain (P : Finset (Finset Item)) (Z : Finset Item) : Prop :=
  (∀ g : Item, ∀ S ∈ P, g ∈ S → ∀ T ∈ P, g ∈ T → S = T) ∧
  (∀ g ∈ Z, ∀ S ∈ P, g ∉ S)

private def Obj (Z : Finset Item) (P : Finset (Finset Item)) (T : Finset Item) : Prop :=
  ∃ c ∈ Z, ∃ U ⊆ P, T = insert c (U.biUnion id)

private def Parts (R : Finset Item) (X : Agent → Finset Item) : Prop :=
  (∀ i, X i ⊆ R) ∧ (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧ ∀ g ∈ R, ∃ i, g ∈ X i

private def Efficient (I : Model Agent Item) (X : Agent → Finset Item) : Prop :=
  ∀ σ : Equiv.Perm Agent, ∑ i, I.utility i (X (σ i)) ≤ ∑ i, I.utility i (X i)

private def Accept (I : Model Agent Item) (X : Agent → Finset Item) : Prop :=
  ∀ i j, I.utility i (X j) ≤ I.utility i (X i) ∨
    ∃ g ∈ X i ∪ X j, I.utility i ((X j).erase g) ≤ I.utility i ((X i).erase g)

private theorem finish (I : Model Agent Item) (X : Agent → Finset Item)
    (hX : Parts Finset.univ X) (he : Efficient I X) (ha : Accept I X) :
    ∃ A, Fairness.EF1 I A ∧ Fairness.EnvyFreeable I A := by
  choose f hf using fun g => hX.2.2 g (Finset.mem_univ g)
  let A : Allocation Agent Item := ⟨f⟩
  have h (i : Agent) : A.bundle i = X i := by
    ext g
    simp only [Allocation.bundle,Finset.mem_filter,Finset.mem_univ,true_and,A]
    exact ⟨fun e => e ▸ hf g, fun hg => by
      by_contra hn
      exact Finset.disjoint_left.mp (hX.2.1 _ _ hn) (hf g) hg⟩
  refine ⟨A,?_,?_⟩
  · intro i j; unfold Fairness.EF1Toward; rw [h,h]; exact ha i j
  · unfold Fairness.EnvyFreeable
    simp_rw [h]
    exact prices (fun i j => I.utility i (X j)) he

private theorem scaleFinish (I : Model Agent Item) (C : Cake Agent) (hC : C.Valid)
    (existence : ∀ J : Model Agent Item,
      (∀ i g, I.value i g < 0 → J.value i g < 0) →
      ∃ A, Fairness.EF1 J A ∧ Fairness.EnvyFreeable J A) :
    ∃ A : MixedAllocation Agent Item, Fairness.EFM I C A := by
  let d := fun i => if 0 < C.utility i cake then C.utility i cake else 1
  have hd (i : Agent) : 0 < d i := by unfold d; split <;> linarith
  let J : Model Agent Item := ⟨fun i g => I.value i g / d i⟩
  have he (i : Agent) (S : Finset Item) : J.utility i S = I.utility i S / d i := by
    simp [Model.utility,J,Finset.sum_div]
  obtain ⟨A,hA,p,hp,hfree⟩ := existence J (fun i g h => div_neg_of_neg_of_pos h (hd i))
  have hef : Fairness.EF1 I A := by
    intro i j
    specialize hA i j
    unfold Fairness.EF1Toward at *
    simpa only [he,ge_iff_le,div_le_div_iff_of_pos_right (hd i)] using hA
  obtain ⟨X,_,hX⟩ := extendItems I C A hC hef p hp (by
    intro i j hi
    have e : d i = C.utility i cake := if_pos hi
    have hw := mul_le_mul_of_nonneg_right (hfree i j) (hd i).le
    rw [he,he,add_mul,add_mul,div_mul_cancel₀ _ (hd i).ne',div_mul_cancel₀ _ (hd i).ne',e] at hw
    linarith)
  exact ⟨X,hX⟩

private def Legal (I : Model Agent Item) (Z : Finset Item) (P : Finset (Finset Item)) : Prop :=
  Plain P Z ∧ (∀ S ∈ P, Bundles.IsMetaGood I S) ∧ (∀ T, Obj Z P T → ∀ i, I.utility i T < 0)

private theorem objSub {Z : Finset Item} {P : Finset (Finset Item)} {T : Finset Item}
    (h : Obj Z P T) : T ⊆ region Z P := by
  obtain ⟨c,hc,U,hU,rfl⟩ := h
  intro g hg
  rcases Finset.mem_insert.mp hg with rfl | h
  · exact Finset.mem_union_left _ hc
  · obtain ⟨S,hS,hg⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨S,hU hS,hg⟩)

private def Row (Z : Finset Item) (P : Finset (Finset Item)) (q : ℕ) (X : Agent → Finset Item) : Prop :=
  (∀ i, X i = ∅ ∨ Obj Z P (X i)) ∧ (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧
    (Finset.univ.filter fun i => X i ≠ ∅).card = q

private theorem rowExists (Z : Finset Item) (P : Finset (Finset Item)) (q : ℕ)
    (hq : q ≤ Fintype.card Agent) (hz : q ≤ Z.card) :
    ∃ X : Agent → Finset Item, Row Z P q X := by
  obtain ⟨A,_,hA⟩ := Finset.exists_subset_card_eq
    (show q ≤ (Finset.univ : Finset Agent).card by simpa using hq)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card A ≤ Fintype.card Z by simpa [hA] using hz)
  let X := fun i => if h : i ∈ A then ({(f ⟨i,h⟩).val} : Finset Item) else ∅
  refine ⟨X,?_,?_,?_⟩
  · intro i
    by_cases hi : i ∈ A
    · exact Or.inr ⟨_,(f ⟨i,hi⟩).property,∅,Finset.empty_subset _,by simp [X,hi]⟩
    · exact Or.inl (by simp [X,hi])
  · intro i j ne
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> simp [X,hi,hj]
    exact ne
  · have he : (Finset.univ.filter fun i => X i ≠ ∅) = A := by
      ext i; by_cases h : i ∈ A <;> simp [X,h]
    rw [he,hA]

private def BestRow (I : Model Agent Item) (Z : Finset Item) (P : Finset (Finset Item))
    (q : ℕ) (X : Agent → Finset Item) : Prop :=
  Row Z P q X ∧ ∀ Y, Row Z P q Y →
    (∑ i, I.utility i (Y i)) ≤ ∑ i, I.utility i (X i) ∧
    ((∑ i, I.utility i (Y i)) = ∑ i, I.utility i (X i) → (∑ i, (Y i).card) ≤ ∑ i, (X i).card)

private theorem bestExists (I : Model Agent Item) (Z : Finset Item) (P : Finset (Finset Item))
    (q : ℕ) (hq : q ≤ Fintype.card Agent) (hz : q ≤ Z.card) :
    ∃ X, BestRow I Z P q X := by
  classical
  let R := Finset.univ.filter (Row (Agent := Agent) Z P q)
  obtain ⟨X,hX⟩ := rowExists Z P q hq hz
  let u := fun Y : Agent → Finset Item => ∑ i, I.utility i (Y i)
  obtain ⟨M,hM,hmax⟩ := Finset.exists_max_image R u
    ⟨X,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hX⟩⟩
  obtain ⟨W,hW,hcard⟩ := Finset.exists_max_image (R.filter fun Y => u Y = u M)
    (fun Y => ∑ i, (Y i).card) ⟨M,Finset.mem_filter.mpr ⟨hM,rfl⟩⟩
  obtain ⟨hW,he⟩ := Finset.mem_filter.mp hW
  refine ⟨W,(Finset.mem_filter.mp hW).2,fun Y hy => ?_⟩
  have hm : Y ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩
  exact ⟨(hmax Y hm).trans_eq he.symm, fun h => hcard Y (Finset.mem_filter.mpr ⟨hm,h.trans he⟩)⟩

variable {I : Model Agent Item} {Z : Finset Item} {P : Finset (Finset Item)}
  {q : ℕ} {X : Agent → Finset Item}

private theorem efficientRow (h : BestRow I Z P q X) : Efficient I X := by
  intro σ
  refine (h.2 (fun i => X (σ i)) ⟨fun i => h.1.1 _,
    fun i j ne => h.1.2.1 _ _ (σ.injective.ne ne),?_⟩).1
  rw [← h.1.2.2]
  apply Finset.card_bij (fun i _ => σ i)
  · simp
  · exact fun _ _ _ _ e => σ.injective e
  · intro j hj; exact ⟨σ.symm j,by simpa using hj,σ.apply_symm_apply _⟩

private theorem betterRow (h : BestRow I Z P q X) (i : Agent) (hi : X i ≠ ∅)
    (Y : Finset Item) (hy : Obj Z P Y) (hd : ∀ j, i ≠ j → Disjoint Y (X j)) :
    I.utility i Y ≤ I.utility i (X i) ∧ (I.utility i Y = I.utility i (X i) → Y.card ≤ (X i).card) := by
  let W := Function.update X i Y
  have hn : Y ≠ ∅ := by obtain ⟨c,_,B,_,rfl⟩ := hy; simp
  have hw : Row Z P q W := by
    refine ⟨?_,?_,?_⟩
    · intro j; by_cases hj : j = i
      · subst j; right; simpa [W] using hy
      · simpa [W,hj] using h.1.1 j
    · intro j k ne
      by_cases hj : j = i
      · subst j; simpa [W,ne.symm] using hd k ne
      by_cases hk : k = i
      · subst k; simpa [W,hj] using (hd j ne.symm).symm
      · simpa [W,hj,hk] using h.1.2.1 j k ne
    · rw [← h.1.2.2]; congr 1; ext j
      by_cases hj : j = i <;> simp [W,hj,hi,hn]
  have eq (α : Type) [AddCommMonoid α] (f : Agent → Finset Item → α) :
      (∑ j, f j (W j)) = f i Y + ∑ j ∈ Finset.univ.erase i, f j (X j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [W,Function.update_self]
    congr 1; apply Finset.sum_congr rfl
    intro j hj; rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  obtain ⟨hu,hc⟩ := h.2 W hw
  rw [eq ℝ I.utility, ← Finset.add_sum_erase _ (fun j => I.utility j (X j)) (Finset.mem_univ i)] at hu hc
  refine ⟨le_of_add_le_add_right hu,fun he => ?_⟩
  specialize hc (by rw [he])
  rw [eq ℕ (fun _ S => S.card),← Finset.add_sum_erase _ (fun j => (X j).card) (Finset.mem_univ i)] at hc
  exact le_of_add_le_add_right hc

private def leftZ (Z : Finset Item) (X : Agent → Finset Item) := Z.filter fun c => ∀ i, c ∉ X i
private def leftP (P : Finset (Finset Item)) (X : Agent → Finset Item) :=
  P.filter fun S => ∀ i, Disjoint S (X i)

private theorem legalSub (h : Legal I Z P) {Z' : Finset Item} {P' : Finset (Finset Item)}
    (hz : Z' ⊆ Z) (hp : P' ⊆ P) : Legal I Z' P' := by
  refine ⟨⟨fun g S hs hg T ht hg' => h.1.1 g S (hp hs) hg T (hp ht) hg',
    fun g hg S hs => h.1.2 g (hz hg) S (hp hs)⟩,fun S hs => h.2.1 S (hp hs),?_⟩
  rintro _ ⟨c,hc,U,hU,rfl⟩
  exact h.2.2 _ ⟨c,hz hc,U,hU.trans hp,rfl⟩

private theorem rowCard (h : Row Z P q X) (hp : Plain P Z) : (leftZ Z X).card = Z.card - q := by
  classical
  let A := Finset.univ.filter fun i => X i ≠ ∅
  have pick (a : A) : ∃ c ∈ Z, c ∈ X a.val ∧ ∀ d ∈ Z, d ∈ X a.val → d = c := by
    obtain ⟨c,hc,U,hU,he⟩ := (h.1 a.val).resolve_left (Finset.mem_filter.mp a.property).2
    rw [he]
    refine ⟨c,hc,Finset.mem_insert_self _ _,?_⟩
    intro d hd hm
    rcases Finset.mem_insert.mp hm with eq | hu
    · exact eq
    · obtain ⟨S,hS,hg⟩ := Finset.mem_biUnion.mp hu
      exact (hp.2 d hd S (hU hS) hg).elim
  choose f hf using pick
  have inj : Function.Injective f := by
    intro a b he; by_contra hn
    exact Finset.disjoint_left.mp (h.2.1 _ _ (fun e => hn (Subtype.ext e)))
      (hf a).2.1 (by rw [he]; exact (hf b).2.1)
  have sub : Finset.univ.image f ⊆ Z := Finset.image_subset_iff.mpr fun a _ => (hf a).1
  have eq : leftZ Z X = Z \ Finset.univ.image f := by
    ext d
    simp only [leftZ,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨hd,hx⟩
      refine ⟨hd,?_⟩
      rintro ⟨a,rfl⟩; exact hx _ (hf a).2.1
    · rintro ⟨hd,hx⟩
      refine ⟨hd,fun i hi => ?_⟩
      let a : A := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.nonempty_iff_ne_empty.mp ⟨d,hi⟩⟩⟩
      exact hx ⟨a,((hf a).2.2 d hd hi).symm⟩
  rw [eq,Finset.card_sdiff_of_subset sub,Finset.card_image_of_injective _ inj,
    Finset.card_univ,Fintype.card_coe]
  exact congrArg (Z.card - ·) h.2.2

private theorem rowRegion (h : Row Z P q X) (hp : Plain P Z) :
    (∀ i, X i ⊆ region Z P) ∧ (∀ i, Disjoint (region (leftZ Z X) (leftP P X)) (X i)) ∧
    (region (leftZ Z X) (leftP P X) ⊆ region Z P) ∧
    ∀ g ∈ region Z P, g ∈ region (leftZ Z X) (leftP P X) ∨ ∃ i, g ∈ X i := by
  classical
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    rcases h.1 i with he | ho
    · rw [he]; exact Finset.empty_subset _
    · exact objSub ho
  · intro i
    apply Finset.disjoint_left.mpr
    intro g hg hx
    rcases Finset.mem_union.mp hg with hz | hb
    · exact (Finset.mem_filter.mp hz).2 i hx
    · obtain ⟨S,hS,hg⟩ := Finset.mem_biUnion.mp hb
      exact Finset.disjoint_left.mp ((Finset.mem_filter.mp hS).2 i) hg hx
  · intro g hg
    rcases Finset.mem_union.mp hg with hz | hb
    · exact Finset.mem_union_left _ (Finset.mem_filter.mp hz).1
    · obtain ⟨S,hS,hg⟩ := Finset.mem_biUnion.mp hb
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨S,(Finset.mem_filter.mp hS).1,hg⟩)
  · intro g hg
    by_cases hex : ∃ i, g ∈ X i
    · exact Or.inr hex
    left
    rcases Finset.mem_union.mp hg with hz | hb
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,not_exists.mp hex⟩)
    obtain ⟨S,hS,hg⟩ := Finset.mem_biUnion.mp hb
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨S,Finset.mem_filter.mpr ⟨hS,?_⟩,hg⟩)
    intro i
    apply Finset.disjoint_left.mpr
    intro x hx hm
    rcases h.1 i with he | ⟨c,hc,U,hU,he⟩
    · simp [he] at hm
    rw [he] at hm
    rcases Finset.mem_insert.mp hm with e | hu
    · subst x; exact hp.2 c hc S hS hx
    obtain ⟨T,hT,hx'⟩ := Finset.mem_biUnion.mp hu
    have e := hp.1 x S hS hx T (hU hT) hx'
    subst T
    exact hex ⟨i,by rw [he]; exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨S,hT,hg⟩)⟩

private theorem allReal (h : Row Z P (Fintype.card Agent) X) (i : Agent) : X i ≠ ∅ :=
  (Finset.card_filter_eq_iff.mp (h.2.2.trans Finset.card_univ.symm)) i (Finset.mem_univ _)

private theorem rowLast (h : BestRow I Z P q X) (hp : Legal I Z P)
    (hq : q = Fintype.card Agent ∨ P = ∅) : leftP P X = ∅ := by
  classical
  rcases hq with rfl | rfl
  · by_contra hn
    obtain ⟨S,hS⟩ := Finset.nonempty_iff_ne_empty.mpr hn
    obtain ⟨hS,hdis⟩ := Finset.mem_filter.mp hS
    obtain ⟨hne,i,hi⟩ := hp.2.1 S hS
    have hx := allReal h.1 i
    have hy : Obj Z P (X i ∪ S) := by
      obtain ⟨c,hc,U,hU,he⟩ := (h.1.1 i).resolve_left hx
      refine ⟨c,hc,insert S U,Finset.insert_subset hS hU,?_⟩
      rw [he,Finset.biUnion_insert]
      ext g; simp [or_assoc,or_comm,or_left_comm]
    have hb := betterRow h i hx _ hy fun j ne => Finset.disjoint_union_left.mpr
      ⟨h.1.2.1 _ _ ne,hdis j⟩
    have hu : I.utility i (X i ∪ S) = I.utility i (X i) + I.utility i S :=
      Finset.sum_union (hdis i).symm
    have eq : I.utility i (X i ∪ S) = I.utility i (X i) := by linarith [hb.1]
    have hc := hb.2 eq
    rw [Finset.card_union_of_disjoint (hdis i).symm] at hc
    have := Finset.card_pos.mpr hne
    omega
  · simp [leftP]

private theorem rowRemove (h : BestRow I Z P q X) (hp : Legal I Z P) (i : Agent) (hi : X i ≠ ∅) :
    ∃ c ∈ X i, 0 ≤ I.utility i ((X i).erase c) := by
  obtain ⟨c,hc,U,hU,he⟩ := (h.1.1 i).resolve_left hi
  have hci : c ∈ X i := by rw [he]; simp
  have b := (betterRow h i hi {c} ⟨c,hc,∅,Finset.empty_subset _,by simp⟩
    (fun j ne => (h.1.2.1 i j ne).mono_left (Finset.singleton_subset_iff.mpr hci))).1
  simp only [Model.utility,Finset.sum_singleton] at b
  exact ⟨c,hci,by unfold Model.utility; linarith [Finset.sum_erase_add (X i) (I.value i) hci]⟩

private def Shift (I : Model Agent Item) (Z : Finset Item) (P : Finset (Finset Item))
    (A : Agent → Finset Item) : Prop := ∀ i j, ∃ g ∈ A i, ∃ T, Obj Z P T ∧
      I.utility i (A j) ≤ I.utility i ((A i).erase g) + I.utility i T

private theorem combineRows (h : BestRow I Z P q X) (hp : Legal I Z P)
    {Y : Agent → Finset Item} (hy : Parts (region (leftZ Z X) (leftP P X)) Y)
    (he : Efficient I Y) (hs : Shift I (leftZ Z X) (leftP P X) Y) :
    let A := fun i => X i ∪ Y i
    Parts (region Z P) A ∧ Efficient I A ∧ Accept I A ∧
      (q = Fintype.card Agent → Shift I Z P A) := by
  classical
  obtain ⟨hx,hdis,hsub,hcov⟩ := rowRegion h.1 hp.1
  let A := fun i => X i ∪ Y i
  have hd (i j : Agent) : Disjoint (X i) (Y j) := (hdis i).symm.mono_right (hy.1 j)
  have part : Parts (region Z P) A := by
    refine ⟨fun i => Finset.union_subset (hx i) ((hy.1 i).trans hsub),?_,?_⟩
    · intro i j ne
      exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr
        ⟨h.1.2.1 _ _ ne,hd _ _⟩,Finset.disjoint_union_right.mpr ⟨(hd _ _).symm,hy.2.1 _ _ ne⟩⟩
    · intro g hg
      rcases hcov g hg with hr | ⟨i,hi⟩
      · obtain ⟨i,hi⟩ := hy.2.2 g hr
        exact ⟨i,Finset.mem_union_right _ hi⟩
      · exact ⟨i,Finset.mem_union_left _ hi⟩
  have val (i j : Agent) : I.utility i (A j) = I.utility i (X j) + I.utility i (Y j) :=
    Finset.sum_union (hd j j)
  have eff : Efficient I A := by
    intro σ
    simp only [val,Finset.sum_add_distrib]
    exact add_le_add (efficientRow h σ) (he σ)
  have cmp (i j : Agent) : ∃ g ∈ A i, I.utility i (A j) ≤ I.utility i ((A i).erase g) + I.utility i (X j) := by
    obtain ⟨g,hg,T,hT,hle⟩ := hs i j
    have hb : I.utility i T ≤ I.utility i (X i) := by
      have hleg : Legal I (leftZ Z X) (leftP P X) :=
        legalSub hp (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      by_cases hi : X i = ∅
      · simpa [hi,Model.utility] using (hleg.2.2 _ hT i).le
      · have ho : Obj Z P T := by
          obtain ⟨c,hc,U,hU,eq⟩ := hT
          exact ⟨c,(Finset.mem_filter.mp hc).1,U,hU.trans (Finset.filter_subset _ _),eq⟩
        exact (betterRow h i hi T ho (fun k _ => (hdis k).mono_left (objSub hT))).1
    have ha : g ∈ A i := Finset.mem_union_right _ hg
    have sub : I.utility i ((A i).erase g) = I.utility i (X i) + I.utility i ((Y i).erase g) := by
      have e := val i i
      unfold Model.utility at *
      linarith [Finset.sum_erase_add (A i) (I.value i) ha,Finset.sum_erase_add (Y i) (I.value i) hg]
    exact ⟨g,ha,by rw [val,sub];linarith⟩
  refine ⟨part,eff,?_,?_⟩
  · intro i j
    by_cases ne : i = j
    · left; rw [ne]
    obtain ⟨g,hg,hg'⟩ := cmp i j
    refine Or.inr ⟨g,Finset.mem_union_left _ hg,?_⟩
    rw [Finset.erase_eq_of_notMem (Finset.disjoint_left.mp (part.2.1 i j ne) hg)]
    have hneg : I.utility i (X j) ≤ 0 := by
      rcases h.1.1 j with eq | ho
      · simp [eq,Model.utility]
      · exact (hp.2.2 _ ho i).le
    linarith
  · intro eq i j
    obtain ⟨g,hg,hle⟩ := cmp i j
    exact ⟨g,hg,X j,(h.1.1 j).resolve_left (allReal (eq ▸ h.1) j),hle⟩

private theorem packRows (I : Model Agent Item) (Z : Finset Item) (P : Finset (Finset Item))
    (hp : Legal I Z P) (hlarge : Fintype.card Agent ≤ Z.card ∨ P = ∅) :
    ∃ X : Agent → Finset Item, Parts (region Z P) X ∧ Efficient I X ∧ Accept I X ∧
      (Fintype.card Agent ≤ Z.card → Fintype.card Agent ∣ Z.card → Shift I Z P X) := by
  classical
  let n := Fintype.card Agent
  have hn : 0 < n := Fintype.card_pos
  by_cases hsmall : Z.card ≤ n
  · obtain ⟨X,h⟩ := bestExists I Z P Z.card hsmall le_rfl
    have hz : leftZ Z X = ∅ := Finset.card_eq_zero.mp (by rw [rowCard h.1 hp.1,Nat.sub_self])
    have hb : leftP P X = ∅ := rowLast h hp (hlarge.imp_left (fun he => le_antisymm hsmall he))
    obtain ⟨hsub,_,_,hcov⟩ := rowRegion h.1 hp.1
    have part : Parts (region Z P) X := by
      refine ⟨hsub,h.1.2.1,?_⟩
      intro g hg
      simpa [hz,hb,region] using hcov g hg
    refine ⟨X,part,efficientRow h,?_,?_⟩
    · intro i j
      by_cases eq : i = j
      · left; rw [eq]
      have hneg : I.utility i (X j) ≤ 0 := by
        rcases h.1.1 j with he | ho
        · simp [he,Model.utility]
        · exact (hp.2.2 _ ho i).le
      by_cases hi : X i = ∅
      · left; simpa [hi,Model.utility] using hneg
      obtain ⟨c,hc,hv⟩ := rowRemove h hp i hi
      refine Or.inr ⟨c,Finset.mem_union_left _ hc,?_⟩
      rw [Finset.erase_eq_of_notMem (Finset.disjoint_left.mp (part.2.1 i j eq) hc)]
      exact hneg.trans hv
    · intro hl _ i j
      have hfull : Row Z P n X := (le_antisymm hsmall hl) ▸ h.1
      obtain ⟨c,hc,hv⟩ := rowRemove h hp i (allReal hfull i)
      exact ⟨c,hc,X j,(h.1.1 j).resolve_left (allReal hfull j),le_add_of_nonneg_left hv⟩
  · let q := if n ∣ Z.card then n else Z.card % n
    have hq : 0 < q ∧ q ≤ n ∧ n ≤ Z.card - q ∧ n ∣ Z.card - q := by
      unfold q
      split
      next hd =>
        have h := Nat.dvd_sub hd (dvd_refl n)
        have hp' : 0 < Z.card - n := by omega
        exact ⟨hn,le_rfl,Nat.le_of_dvd hp' h,h⟩
      next hd =>
        have h1 := Nat.mod_lt Z.card hn
        have h2 : Z.card % n ≠ 0 := fun e => hd (Nat.dvd_of_mod_eq_zero e)
        have h3 : Z.card - Z.card % n = n * (Z.card / n) := by
          have := Nat.mod_add_div Z.card n; omega
        rw [h3]
        exact ⟨by omega,h1.le, Nat.le_of_dvd (by omega) (dvd_mul_right _ _),dvd_mul_right _ _⟩
    obtain ⟨X,h⟩ := bestExists I Z P q hq.2.1 (by omega)
    have hs : Legal I (leftZ Z X) (leftP P X) := legalSub hp (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have heq := rowCard h.1 hp.1
    have hl : Fintype.card Agent ≤ (leftZ Z X).card := by rw [heq]; exact hq.2.2.1
    have hdiv : Fintype.card Agent ∣ (leftZ Z X).card := by rw [heq]; exact hq.2.2.2
    obtain ⟨Y,hy,he,_,hshift⟩ := packRows I _ _ hs (Or.inl hl)
    obtain ⟨hpart,heff,hacc,hsh⟩ := combineRows h hp hy he (hshift hl hdiv)
    exact ⟨_,hpart,heff,hacc,fun _ hd => hsh (if_pos hd)⟩
termination_by Z.card
decreasing_by omega

private def BlockFamily (I : Model Agent Item) (P : Finset (Finset Item)) : Prop :=
  (∀ g, ∀ S ∈ P, g ∈ S → ∀ T ∈ P, g ∈ T → S = T) ∧ ∀ S ∈ P, Bundles.IsMetaGood I S

private theorem decompose (I : Model Agent Item) :
    ∃ (Z : Finset Item) (P : Finset (Finset Item)), Legal I Z P ∧ region Z P = Finset.univ ∧
      ∀ S ∈ P, Bundles.GoodMinimal I S := by
  classical
  let R := Finset.univ.filter (BlockFamily I)
  have he : (∅ : Finset (Finset Item)) ∈ R := by simp [R,BlockFamily]
  obtain ⟨M,hM,hmax⟩ := Finset.exists_max_image R (fun Q => (Q.biUnion id).card) ⟨∅,he⟩
  obtain ⟨P,hP,hnum⟩ := Finset.exists_max_image
    (R.filter fun Q => (Q.biUnion id).card = (M.biUnion id).card) Finset.card
    ⟨M,Finset.mem_filter.mpr ⟨hM,rfl⟩⟩
  obtain ⟨hP,hcard⟩ := Finset.mem_filter.mp hP
  obtain ⟨hd,hg⟩ := (Finset.mem_filter.mp hP).2
  let Z := Finset.univ \ P.biUnion id
  have hz (g : Item) (h : g ∈ Z) (S : Finset Item) (hS : S ∈ P) : g ∉ S :=
    fun e => (Finset.mem_sdiff.mp h).2 (Finset.mem_biUnion.mpr ⟨S,hS,e⟩)
  refine ⟨Z,P,⟨⟨hd,hz⟩,hg,?_⟩,?_,?_⟩
  · rintro _ ⟨c,hc,U,hU,rfl⟩ i
    by_contra! hn
    let T := insert c (U.biUnion id)
    let Q := insert T (P \ U)
    have dis (g : Item) (S : Finset Item) (hS : S ∈ P \ U) (hs : g ∈ S) : g ∉ T := by
      obtain ⟨hs',hsu⟩ := Finset.mem_sdiff.mp hS
      intro h
      rcases Finset.mem_insert.mp h with rfl | h
      · exact hz _ hc _ hs' hs
      obtain ⟨A,hA,hg⟩ := Finset.mem_biUnion.mp h
      exact hsu ((hd g A (hU hA) hg S hs' hs) ▸ hA)
    have hQ : Q ∈ R := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩
      · intro g S hS hs A hA ha
        rcases Finset.mem_insert.mp hS with rfl | hS <;>
          rcases Finset.mem_insert.mp hA with rfl | hA
        · rfl
        · exact (dis _ _ hA ha hs).elim
        · exact (dis _ _ hS hs ha).elim
        · exact hd _ S (Finset.mem_sdiff.mp hS).1 hs A (Finset.mem_sdiff.mp hA).1 ha
      · intro S hS
        rcases Finset.mem_insert.mp hS with rfl | hS
        · exact ⟨⟨c,Finset.mem_insert_self _ _⟩,i,hn⟩
        · exact hg S (Finset.mem_sdiff.mp hS).1
    have hlt : P.biUnion id ⊂ Q.biUnion id := by
      constructor
      · intro g hm
        obtain ⟨S,hS,hs⟩ := Finset.mem_biUnion.mp hm
        by_cases h : S ∈ U
        · exact Finset.mem_biUnion.mpr ⟨T,Finset.mem_insert_self _ _,
            Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨S,h,hs⟩)⟩
        · exact Finset.mem_biUnion.mpr ⟨S,Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hS,h⟩),hs⟩
      · exact fun sub => (Finset.mem_sdiff.mp hc).2 (sub (Finset.mem_biUnion.mpr
          ⟨T,Finset.mem_insert_self _ _,Finset.mem_insert_self _ _⟩))
    exact (Finset.card_lt_card hlt).not_ge ((hmax Q hQ).trans_eq hcard.symm)
  · ext g; simp [region,Z]
  · intro S hS
    refine ⟨hg _ hS,?_⟩
    intro i g hgs hi
    by_contra! hn
    let T := S.erase g
    have hne : T.Nonempty := by
      by_contra he
      have ht : S.erase g = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
      simp [ht,Model.utility] at hn
    let Q := insert {g} (insert T (P.erase S))
    have sep (A : Finset Item) (hA : A ∈ P.erase S) (x : Item) (hx : x ∈ A) : x ∉ S := by
      obtain ⟨ne,ha⟩ := Finset.mem_erase.mp hA
      exact fun hs => ne (hd x A ha hx S hS hs)
    have hQ : Q ∈ R := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩
      · intro x
        specialize hd x
        have sep' (A : Finset Item) (ha : A ∈ P.erase S) (hx : x ∈ A) := sep A ha x hx
        clear * - hd sep' hgs
        unfold Q T
        simp only [Finset.mem_insert]
        grind
      · intro A hA
        rcases Finset.mem_insert.mp hA with rfl | hA
        · exact ⟨Finset.singleton_nonempty _,i,by simpa [Model.utility] using hi⟩
        rcases Finset.mem_insert.mp hA with rfl | hA
        · exact ⟨hne,i,hn.le⟩
        · exact hg _ (Finset.mem_erase.mp hA).2
    have heq : Q.biUnion id = P.biUnion id := by
      unfold Q T
      rw [Finset.biUnion_insert,Finset.biUnion_insert]
      have h : P.biUnion id = S ∪ (P.erase S).biUnion id := by
        simpa only [Finset.insert_erase hS,id_eq] using
          (Finset.biUnion_insert (s := P.erase S) (t := id) (a := S))
      rw [h]; ext x; simp; grind
    have ha : {g} ∉ insert T (P.erase S) := by
      intro h
      rcases Finset.mem_insert.mp h with h | h
      · have : g ∈ T := by rw [← h];simp
        exact Finset.notMem_erase _ _ this
      · exact sep _ h _ (Finset.mem_singleton_self _) hgs
    have hb : T ∉ P.erase S := by
      intro h
      obtain ⟨x,hx⟩ := hne
      exact sep T h _ hx (Finset.mem_erase.mp hx).2
    have hc := hnum Q (Finset.mem_filter.mpr ⟨hQ,by rw [heq,hcard]⟩)
    change Q.card ≤ P.card at hc
    unfold Q at hc
    rw [Finset.card_insert_of_notMem ha,Finset.card_insert_of_notMem hb,
      Finset.card_erase_of_mem hS] at hc
    omega

private def Allowed (P : Finset (Finset Item)) (X : Agent → Finset Item) : Prop :=
  (∀ i, X i = ∅ ∨ X i ∈ P) ∧ (∀ i j, i ≠ j → Disjoint (X i) (X j))

private theorem pickGoods (I : Model Agent Item) (P : Finset (Finset Item)) (hP : P.Nonempty)
    (hp : BlockFamily I P) :
    ∃ X : Agent → Finset Item, Allowed P X ∧ Efficient I X ∧
      (∃ i, X i ∈ P) ∧ (∀ i, 0 ≤ I.utility i (X i)) ∧
      ∀ i S, S ∈ P → (∀ j, S ≠ X j) → I.utility i S ≤ I.utility i (X i) := by
  classical
  let R := Finset.univ.filter (Allowed (Agent := Agent) P)
  let u := fun Y : Agent → Finset Item => ∑ i, I.utility i (Y i)
  have hr : (fun _ => ∅) ∈ R := by simp [R,Allowed]
  obtain ⟨M,hM,hmax⟩ := Finset.exists_max_image R u ⟨_,hr⟩
  obtain ⟨X,hX,htie⟩ := Finset.exists_max_image (R.filter fun Y => u Y = u M)
    (fun Y => ∑ i, (Y i).card) ⟨M,Finset.mem_filter.mpr ⟨hM,rfl⟩⟩
  obtain ⟨hx,he⟩ := Finset.mem_filter.mp hX
  obtain ⟨h0,h1⟩ := (Finset.mem_filter.mp hx).2
  have better (Y : Agent → Finset Item) (hy : Allowed P Y) :
      u Y ≤ u X ∧ (u Y = u X → (∑ i, (Y i).card) ≤ ∑ i, (X i).card) := by
    have hy' : Y ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩
    exact ⟨(hmax Y hy').trans_eq he.symm,
      fun h => htie Y (Finset.mem_filter.mpr ⟨hy',h.trans he⟩)⟩
  have single (i : Agent) (S : Finset Item) (hs : S = ∅ ∨ S ∈ P)
      (hd : ∀ j, i ≠ j → Disjoint S (X j)) :
      I.utility i S ≤ I.utility i (X i) ∧ (I.utility i S = I.utility i (X i) → S.card ≤ (X i).card) := by
    let W := Function.update X i S
    have hw : Allowed P W := by
      constructor
      · intro j; by_cases hj : j = i
        · subst j; simpa [W] using hs
        · simpa [W,hj] using h0 j
      · intro j k ne
        by_cases hj : j = i
        · subst j; simpa [W,ne.symm] using hd k ne
        by_cases hk : k = i
        · subst k; simpa [W,hj] using (hd j ne.symm).symm
        · simpa [W,hj,hk] using h1 j k ne
    have eq (α : Type) [AddCommMonoid α] (f : Agent → Finset Item → α) :
        (∑ j, f j (W j)) = f i S + ∑ j ∈ Finset.univ.erase i, f j (X j) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [W,Function.update_self]
      congr 1; apply Finset.sum_congr rfl
      intro j hj; rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    obtain ⟨hu,hc⟩ := better W hw
    unfold u at hu hc
    rw [eq ℝ I.utility, ← Finset.add_sum_erase _ (fun j => I.utility j (X j)) (Finset.mem_univ i)] at hu hc
    refine ⟨le_of_add_le_add_right hu,fun e => ?_⟩
    specialize hc (by rw [e])
    rw [eq ℕ (fun _ T => T.card),← Finset.add_sum_erase _ (fun j => (X j).card) (Finset.mem_univ i)] at hc
    exact le_of_add_le_add_right hc
  refine ⟨X,⟨h0,h1⟩,?_,?_,?_,?_⟩
  · intro σ
    exact (better (fun i => X (σ i)) ⟨fun i => h0 _,fun i j ne => h1 _ _ (σ.injective.ne ne)⟩).1
  · by_contra! hn
    have hx' (i : Agent) : X i = ∅ := (h0 i).resolve_right (hn i)
    obtain ⟨S,hS⟩ := hP
    obtain ⟨hne,i,hi⟩ := hp.2 _ hS
    have hb := single i S (Or.inr hS) (fun j _ => by simp [hx'])
    have hle := hb.1
    have hu : I.utility i (X i) = 0 := by simp [hx',Model.utility]
    have := hb.2 (by linarith)
    exact (Finset.card_pos.mpr hne).not_ge (by simpa [hx'] using this)
  · intro i; simpa [Model.utility] using (single i ∅ (Or.inl rfl) (by simp)).1
  · intro i S hS hn
    apply (single i S (Or.inr hS) ?_).1
    intro j _
    rcases h0 j with h | h
    · simp [h]
    · exact Finset.disjoint_left.mpr fun g hg hxg => hn j (hp.1 g S hS hg _ h hxg)

private def PositivePack (I : Model Agent Item) (P : Finset (Finset Item))
    (Y : Agent → Finset Item) : Prop :=
  Parts (P.biUnion id) Y ∧ Efficient I Y ∧ (∀ i, 0 ≤ I.utility i (Y i)) ∧
  (∀ i, (∀ S ∈ P, I.utility i S < 0) → Y i = ∅ ∧ ∀ j, I.utility i (Y j) ≤ 0) ∧
  ∀ i j, Y j = ∅ ∨ ∃ S ∈ P, S ⊆ Y j ∧
    I.utility i (Y j) ≤ I.utility i (Y i) + I.utility i S

private theorem packGoods (I : Model Agent Item) (P : Finset (Finset Item))
    (hp : BlockFamily I P) : ∃ Y, PositivePack I P Y := by
  classical
  by_cases hP : P.Nonempty
  · obtain ⟨X,⟨h0,h1⟩,he,⟨a,ha⟩,hn,hbest⟩ := pickGoods I P hP hp
    let Q := P.filter fun S => ∀ j, S ≠ X j
    have hsub : Q ⊆ P := Finset.filter_subset _ _
    have hlt : Q.card < P.card := by
      apply Finset.card_lt_card
      exact ⟨hsub,fun h => (Finset.mem_filter.mp (h ha)).2 a rfl⟩
    have hq : BlockFamily I Q := ⟨fun g S hs hg T ht ht' => hp.1 g _ (hsub hs) hg _ (hsub ht) ht',
      fun S hs => hp.2 _ (hsub hs)⟩
    obtain ⟨Y,hy,heY,hnY,hneg,hshift⟩ := packGoods I Q hq
    let A := fun i => X i ∪ Y i
    have hd (i j : Agent) : Disjoint (X i) (Y j) := by
      rcases h0 i with h | h
      · simp [h]
      apply Finset.disjoint_left.mpr
      intro g hx hg
      obtain ⟨S,hS,hs⟩ := Finset.mem_biUnion.mp (hy.1 j hg)
      exact (Finset.mem_filter.mp hS).2 i (hp.1 g S (hsub hS) hs _ h hx)
    have val (i j : Agent) : I.utility i (A j) = I.utility i (X j) + I.utility i (Y j) :=
      Finset.sum_union (hd j j)
    refine ⟨A,⟨?_,?_,?_⟩,?_,?_,?_,?_⟩
    · intro i g hg
      rcases Finset.mem_union.mp hg with hx | hx
      · rcases h0 i with h | h
        · simp [h] at hx
        · exact Finset.mem_biUnion.mpr ⟨X i,h,hx⟩
      obtain ⟨S,hS,hs⟩ := Finset.mem_biUnion.mp (hy.1 i hx)
      exact Finset.mem_biUnion.mpr ⟨S,hsub hS,hs⟩
    · intro i j ne
      exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr
        ⟨h1 _ _ ne,hd _ _⟩,Finset.disjoint_union_right.mpr ⟨(hd _ _).symm,hy.2.1 _ _ ne⟩⟩
    · intro g hg
      obtain ⟨S,hS,hs⟩ := Finset.mem_biUnion.mp hg
      by_cases h : ∀ j, S ≠ X j
      · obtain ⟨i,hi⟩ := hy.2.2 _ (Finset.mem_biUnion.mpr ⟨S,Finset.mem_filter.mpr ⟨hS,h⟩,hs⟩)
        exact ⟨i,Finset.mem_union_right _ hi⟩
      push Not at h
      obtain ⟨i,rfl⟩ := h
      exact ⟨i,Finset.mem_union_left _ hs⟩
    · intro σ
      simp only [val,Finset.sum_add_distrib]
      exact add_le_add (he σ) (heY σ)
    · intro i; rw [val]; exact add_nonneg (hn i) (hnY i)
    · intro i hi
      obtain ⟨hy0,hu⟩ := hneg i fun S hS => hi S (hsub hS)
      have hx : X i = ∅ := (h0 i).resolve_right fun h => (hi _ h).not_ge (hn i)
      refine ⟨by simp [A,hx,hy0],fun j => ?_⟩
      rw [val]
      refine add_nonpos ?_ (hu j)
      rcases h0 j with h | h
      · simp [h,Model.utility]
      · exact (hi _ h).le
    · intro i j
      have cmp : I.utility i (Y j) ≤ I.utility i (A i) := by
        rw [val]
        rcases hshift i j with h | ⟨T,hT,_,hle⟩
        · simpa [h,Model.utility] using add_nonneg (hn i) (hnY i)
        · linarith [hbest i T (hsub hT) (Finset.mem_filter.mp hT).2]
      rcases h0 j with h | h
      · have hx : A j = Y j := by simp [A,h]
        rw [hx]
        rcases hshift i j with h | ⟨T,hT,hs,hle⟩
        · exact Or.inl h
        · exact Or.inr ⟨T,hsub hT,hs,by rw [val]; linarith [hn i]⟩
      · exact Or.inr ⟨X j,h,Finset.subset_union_left,by rw [val i j]; linarith⟩
  · refine ⟨fun _ => ∅,?_⟩
    simp [PositivePack,Parts,Efficient,Model.utility,Finset.not_nonempty_iff_eq_empty.mp hP]
termination_by P.card

private theorem acceptGoods {Y : Agent → Finset Item} (h : PositivePack I P Y)
    (hmin : ∀ S ∈ P, Bundles.GoodMinimal I S) (i j : Agent) (ne : i ≠ j) :
    I.utility i (Y j) ≤ I.utility i (Y i) ∨
      ∃ g ∈ Y j, I.utility i ((Y j).erase g) ≤ I.utility i (Y i) := by
  rcases h.2.2.2.2 i j with he | ⟨S,hS,hs,hle⟩
  · left; simpa [he,Model.utility] using h.2.2.1 i
  by_cases hnn : I.utility i S ≤ 0
  · left; linarith
  have hex : ∃ g ∈ S, 0 ≤ I.value i g := by
    by_contra! hn; exact hnn (Finset.sum_nonpos fun g hg => (hn g hg).le)
  obtain ⟨g,hg,hv⟩ := hex
  have h0 := (hmin _ hS).2 i g hg hv
  right; refine ⟨g,hs hg,?_⟩
  unfold Model.utility at *
  linarith [Finset.sum_erase_add S (I.value i) hg, Finset.sum_erase_add (Y j) (I.value i) (hs hg)]

variable {D : ExpansionInput Agent Item} {s : ExpansionState Agent Item D}

private theorem efficientChores (I : Model Agent Item) (s : ExpansionState Agent Item D)
    (F : CoverMatching D.k Agent) (hf : IsMaximumMatching (s.weights I D) F)
    (X : Agent → Finset Item) (hx : ∀ q, X (F.recipient q) = s.bundle D q)
    (h0 : ∀ i, (¬ ∃ q, F.recipient q = i) → X i = ∅) : Efficient I X := by
  have eq (σ : Equiv.Perm Agent) :
      matchingValue (s.weights I D) (⟨σ.symm ∘ F.recipient,
        σ.symm.injective.comp F.injective_recipient⟩ : CoverMatching D.k Agent) =
        ∑ i, I.utility i (X (σ i)) := by
    apply Finset.sum_of_injOn (σ.symm ∘ F.recipient)
      (σ.symm.injective.comp F.injective_recipient).injOn (fun _ _ => Finset.mem_univ _)
    · intro i _ hi
      have h : ¬ ∃ q, F.recipient q = σ i := by
        rintro ⟨q,hq⟩
        exact hi ⟨q,Finset.mem_univ _,by simp [hq]⟩
      simp [h0 _ h,Model.utility]
    · intro q _
      simp [hx,ExpansionState.weights]
  intro σ
  have base : matchingValue (s.weights I D) F = ∑ i, I.utility i (X i) := eq (Equiv.refl _)
  rw [← eq σ,← base]; exact hf _

private theorem joinSmall (I : Model Agent Item) (D : ExpansionInput Agent Item)
    (hc : Function.Injective D.chore) (hz : Finset.univ.image D.chore = Z)
    (hp : Legal I Z D.P) (hmin : ∀ S ∈ D.P, Bundles.GoodMinimal I S)
    (s : ExpansionState Agent Item D) (F : CoverMatching D.k Agent)
    (hout : Algorithm7Output I D s F) :
    ∃ A : Agent → Finset Item, Parts (region Z D.P) A ∧ Efficient I A ∧ Accept I A := by
  classical
  obtain ⟨hf,hneg⟩ := terminalFacts I s F hout.2
  have hd : Apart D.P ∅ (Finset.univ.image D.chore) := by
    rw [hz]; intro g
    exact ⟨hp.1.1 g,fun S hS hg => ⟨Finset.notMem_empty _,fun h => hp.1.2 _ h _ hS hg⟩,
      fun h => (Finset.notMem_empty _ h).elim⟩
  have hl := layoutReach hout.1
  have hsub := hl.1.2.1
  have hch (q : Fin D.k) : D.chore q ∈ Z := hz ▸ Finset.mem_image_of_mem _ (Finset.mem_univ q)
  have ho (q : Fin D.k) : Obj Z D.P (s.bundle D q) := ⟨_,hch q,_,hl.1.1 q,rfl⟩
  have hg : BlockFamily I s.residual :=
    ⟨fun g S hs hg T ht ht' => hp.1.1 g _ (hsub hs) hg _ (hsub ht) ht',
      fun S hs => hp.2.1 _ (hsub hs)⟩
  obtain ⟨Y,hy⟩ := packGoods I s.residual hg
  have hy0 (q : Fin D.k) := hy.2.2.2.1 (F.recipient q) (hneg q)
  let X := fun i => if h : ∃ q, F.recipient q = i then s.bundle D (Classical.choose h) else ∅
  have hx (q : Fin D.k) : X (F.recipient q) = s.bundle D q := by
    unfold X
    split
    next h => rw [F.injective_recipient (Classical.choose_spec h)]
    next h => exact (h ⟨q,rfl⟩).elim
  have hx0 (i : Agent) (h : ¬ ∃ q, F.recipient q = i) : X i = ∅ := dif_neg h
  let A := fun i => X i ∪ Y i
  have matched (q : Fin D.k) : A (F.recipient q) = s.bundle D q := by simp [A,hx,(hy0 q).1]
  have unmatched (i : Agent) (h : ¬ ∃ q, F.recipient q = i) : A i = Y i := by simp [A,hx0 i h]
  have disXY (i j : Agent) : Disjoint (X i) (Y j) := by
    by_cases h : ∃ q, F.recipient q = i
    · obtain ⟨q,rfl⟩ := h
      rw [hx]
      apply Finset.disjoint_left.mpr
      intro g ha hb
      obtain ⟨T,hT,hg⟩ := Finset.mem_biUnion.mp (hy.1.1 j hb)
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hp.1.2 _ (hch q) T (hsub hT) hg
      · obtain ⟨S,hS,hs⟩ := Finset.mem_biUnion.mp ha
        have e := hp.1.1 g S (hl.1.1 q hS) hs T (hsub hT) hg
        exact Finset.disjoint_left.mp (hl.1.2.2 q) hS (e.symm ▸ hT)
    · simp [hx0 i h]
  have disX (i j : Agent) (hne : i ≠ j) : Disjoint (X i) (X j) := by
    by_cases hi : ∃ q, F.recipient q = i
    · by_cases hj : ∃ q, F.recipient q = j
      · obtain ⟨q,rfl⟩ := hi
        obtain ⟨r,rfl⟩ := hj
        have ne : q ≠ r := fun e => hne (congrArg F.recipient e)
        rw [hx,hx]
        apply Finset.disjoint_left.mpr
        intro g h1 h2
        rcases Finset.mem_insert.mp h1 with e | h1
        · subst g
          rcases Finset.mem_insert.mp h2 with e | h2
          · exact ne (hc e)
          obtain ⟨T,hT,ht⟩ := Finset.mem_biUnion.mp h2
          exact hp.1.2 _ (hch q) _ (hl.1.1 r hT) ht
        obtain ⟨S,hS,hs⟩ := Finset.mem_biUnion.mp h1
        rcases Finset.mem_insert.mp h2 with e | h2
        · subst g; exact hp.1.2 _ (hch r) _ (hl.1.1 q hS) hs
        obtain ⟨T,hT,ht⟩ := Finset.mem_biUnion.mp h2
        have e := hp.1.1 g S (hl.1.1 q hS) hs T (hl.1.1 r hT) ht
        exact Finset.disjoint_left.mp (hl.2.1 _ _ ne) hS (e.symm ▸ hT)
      · simp [hx0 j hj]
    · simp [hx0 i hi]
  have part : Parts (region Z D.P) A := by
    refine ⟨?_,?_,?_⟩
    · intro i
      by_cases hi : ∃ q, F.recipient q = i
      · obtain ⟨q,rfl⟩ := hi
        rw [matched]; exact objSub (ho q)
      · rw [unmatched _ hi]
        intro g hg
        obtain ⟨T,hT,ht⟩ := Finset.mem_biUnion.mp (hy.1.1 i hg)
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨T,hsub hT,ht⟩)
    · intro i j ne
      exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr
        ⟨disX i j ne,disXY _ _⟩,Finset.disjoint_union_right.mpr ⟨(disXY _ _).symm,hy.1.2.1 _ _ ne⟩⟩
    · intro g hg
      rcases Finset.mem_union.mp hg with h | h
      · rw [← hz] at h
        obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp h
        exact ⟨F.recipient q,by rw [matched]; exact Finset.mem_insert_self _ _⟩
      obtain ⟨S,hS,hs⟩ := Finset.mem_biUnion.mp h
      rcases hl.2.2 S hS with hr | ⟨q,hq⟩
      · obtain ⟨i,hi⟩ := hy.1.2.2 g (Finset.mem_biUnion.mpr ⟨S,hr,hs⟩)
        exact ⟨i,Finset.mem_union_right _ hi⟩
      · refine ⟨F.recipient q,?_⟩
        rw [matched]
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨S,hq,hs⟩)
  have val (i j : Agent) : I.utility i (A j) = I.utility i (X j) + I.utility i (Y j) :=
    Finset.sum_union (disXY j j)
  refine ⟨A,part,?_,?_⟩
  · intro σ
    simp only [val,Finset.sum_add_distrib]
    exact add_le_add (efficientChores I s F hf X hx hx0 σ) (hy.2.1 σ)
  · intro i j
    by_cases ne : i = j
    · left; rw [ne]
    by_cases hi : ∃ q, F.recipient q = i
    · obtain ⟨q,rfl⟩ := hi
      have hle : I.utility (F.recipient q) (A j) ≤ 0 := by
        by_cases hj : ∃ r, F.recipient r = j
        · obtain ⟨r,rfl⟩ := hj
          rw [matched]; exact (hp.2.2 _ (ho r) _).le
        · rw [unmatched _ hj]; exact (hy0 q).2 j
      have hmem : D.chore q ∈ A (F.recipient q) := by rw [matched];exact Finset.mem_insert_self _ _
      have hn : D.chore q ∉ (s.attached q).biUnion id := by
        intro hm
        obtain ⟨S,hS,hg⟩ := Finset.mem_biUnion.mp hm
        exact hp.1.2 _ (hch q) _ (hl.1.1 q hS) hg
      refine Or.inr ⟨D.chore q,Finset.mem_union_left _ hmem,?_⟩
      rw [Finset.erase_eq_of_notMem (Finset.disjoint_left.mp (part.2.1 _ _ ne) hmem),matched,
        ExpansionState.bundle,Finset.erase_insert hn]
      exact hle.trans (attachment I D hd s hout.1 F hf q)
    · rw [unmatched _ hi]
      by_cases hj : ∃ r, F.recipient r = j
      · obtain ⟨r,rfl⟩ := hj
        left; rw [matched]
        exact (hp.2.2 _ (ho r) _).le.trans (hy.2.2.1 i)
      · rw [unmatched _ hj]
        rcases acceptGoods hy (fun S hS => hmin _ (hsub hS)) i j ne with h | ⟨g,hg,h⟩
        · exact Or.inl h
        · refine Or.inr ⟨g,Finset.mem_union_right _ hg,?_⟩
          rw [Finset.erase_eq_of_notMem (Finset.disjoint_left.mp (hy.1.2.1 _ _ (Ne.symm ne)) hg)]
          exact h

theorem solution {Agent Item : Type} [Fintype Agent] [Nonempty Agent]
    [DecidableEq Agent] [Fintype Item] [DecidableEq Item]
    (I : Model Agent Item) (C : Cake Agent) (hC : C.Valid) :
    ∃ A : MixedAllocation Agent Item, Fairness.EFM I C A := by
  classical
  apply scaleFinish I C hC
  intro J _
  obtain ⟨Z,P,hp,hcover,hmin⟩ := decompose J
  by_cases hl : Fintype.card Agent ≤ Z.card
  · obtain ⟨X,hX,he,ha,_⟩ := packRows J Z P hp (Or.inl hl)
    rw [hcover] at hX
    exact finish J X hX he ha
  by_cases hz : Z.Nonempty
  · let D : ExpansionInput Agent Item := ⟨Z.card,fun q => (Z.equivFin.symm q).val,P⟩
    have hc : Function.Injective D.chore := Subtype.val_injective.comp Z.equivFin.symm.injective
    have he : Finset.univ.image D.chore = Z := by
      ext g
      constructor
      · intro hg
        obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hg
        exact (Z.equivFin.symm q).property
      · intro hg
        exact Finset.mem_image.mpr ⟨Z.equivFin ⟨g,hg⟩,Finset.mem_univ _,by simp [D]⟩
    obtain ⟨s,F,hr,ht⟩ := terminalExists J D (Finset.card_pos.mpr hz) (le_of_not_ge hl)
      (⟨fun _ => ∅,D.P⟩ : ExpansionState Agent Item D)
    obtain ⟨A,hA,heff,hacc⟩ := joinSmall J D hc he hp hmin s F ⟨hr,ht⟩
    change Parts (region Z P) A at hA
    rw [hcover] at hA
    exact finish J A hA heff hacc
  · have hz0 := Finset.not_nonempty_iff_eq_empty.mp hz
    obtain ⟨Y,hY⟩ := packGoods J P ⟨hp.1.1,hp.2.1⟩
    have he : P.biUnion id = Finset.univ := by simpa [region,hz0] using hcover
    refine finish J Y (he ▸ hY.1) hY.2.1 ?_
    intro i j
    by_cases ne : i = j
    · left; rw [ne]
    rcases acceptGoods hY hmin i j ne with h | ⟨g,hg,h⟩
    · exact Or.inl h
    · refine Or.inr ⟨g,Finset.mem_union_right _ hg,?_⟩
      rw [Finset.erase_eq_of_notMem (Finset.disjoint_left.mp (hY.1.2.1 _ _ (Ne.symm ne)) hg)]
      exact h

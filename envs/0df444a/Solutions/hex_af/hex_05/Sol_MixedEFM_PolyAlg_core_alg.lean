-- Prove2me | solution 1 for MixedEFM.PolyAlg.core_alg
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:40:37.499997+00:00
-- url     : https://prove2.me/submissions/a02cbfb3-65e1-4434-ac73-9053c557a1e2

import Theorems.hex_cb.hex_17.Thm_MixedEFM_PolyAlg_extend_perm
import Theorems.hex_9e.hex_61.Thm_MixedEFM_PolyAlg_forced_assignment
import Theorems.hex_98.hex_e1.Thm_LexAssign_lex_assignment_polytime
import Definitions.hex_36.hex_54.Def_MixedEFM_Algorithm7Output
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_83.hex_39.Def_BuhaiPapers_Background_PolyTime_Rat
import Definitions.hex_ab.hex_0a.Def_Complexitylib_0ebd467_Tactic_PolyTime_Init
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Rat
import Definitions.hex_5f.hex_13.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Div

-- ===== MathLayer =====

open MixedEFM
noncomputable section

namespace MixedEFM.Alg


section
section
variable {Agent : Type} [Fintype Agent] {k : ℕ}

theorem vle (w : Agent → Fin k → ℝ) (v : Agent → ℝ) (F : CoverMatching k Agent)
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

theorem switchPath (w w' : Agent → Fin k → ℝ) (q₀ : Fin k) (v : Agent → ℝ)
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

theorem separate (F G : CoverMatching k Agent) (p r q₀ : Fin k) (hne : p ≠ r)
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

theorem pathBound (w what : Agent → Fin k → ℝ) (q0 : Fin k) (v : Agent → ℝ)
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

theorem optle (w : Agent → Fin k → ℝ) (F : CoverMatching k Agent) :
    matchingValue w F ≤ OPT w := by
  have hf : Finite (CoverMatching k Agent) := Finite.of_injective CoverMatching.recipient
    (by rintro ⟨a,ha⟩ ⟨b,hb⟩ h; change a = b at h; subst b; rfl)
  unfold OPT
  refine le_csSup ?_ ⟨F,rfl⟩
  exact (Set.finite_range (matchingValue w)).bddAbove.mono (by rintro _ ⟨G,rfl⟩; exact ⟨G,rfl⟩)

theorem diff (w w' : Agent → Fin k → ℝ) (p : Fin k) (F : CoverMatching k Agent)
    (h : ∀ a r, r ≠ p → w' a r = w a r) :
    matchingValue w' F - matchingValue w F = w' (F.recipient p) p - w (F.recipient p) p := by
  unfold matchingValue
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_eq_single_of_mem p (Finset.mem_univ _)
  intro x _ hx; rw [h _ x hx,sub_self]

end

variable {Agent Item : Type} [Fintype Agent] [Nonempty Agent] [DecidableEq Agent]
  [Fintype Item] [DecidableEq Item]

def Apart (B : Finset (Finset Item)) (X Z : Finset Item) : Prop :=
  ∀ g : Item,
    (∀ S ∈ B, g ∈ S → ∀ T ∈ B, g ∈ T → S = T) ∧
    (∀ S ∈ B, g ∈ S → g ∉ X ∧ g ∉ Z) ∧ (g ∈ X → g ∉ Z)

theorem Apart.pair {B : Finset (Finset Item)} {X Z : Finset Item} (h : Apart B X Z)
    {N : Finset (Finset Item)} (hn : N ⊆ B) : Set.PairwiseDisjoint (N : Set (Finset Item)) id := by
  intro S hS T hT ne
  exact Finset.disjoint_left.mpr fun g hg htg => ne ((h g).1 S (hn hS) hg T (hn hT) htg)


variable {D : ExpansionInput Agent Item}
def Safe (s : ExpansionState Agent Item D) : Prop :=
  (∀ q, s.attached q ⊆ D.P) ∧ s.residual ⊆ D.P ∧ ∀ q, Disjoint (s.attached q) s.residual

theorem safeStep {s t : ExpansionState Agent Item D} (hs : Safe s)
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

theorem weight (I : Model Agent Item) (s : ExpansionState Agent Item D)
    (hd : Apart D.P ∅ (Finset.univ.image D.chore)) (hs : Safe s) (a : Agent) (q : Fin D.k) :
    s.weights I D a q = I.value a (D.chore q) + ∑ S ∈ s.attached q, I.utility a S := by
  have hn : D.chore q ∉ (s.attached q).biUnion id := by
    intro e
    obtain ⟨T,hT,hc⟩ := Finset.mem_biUnion.mp e
    exact ((hd _).2.1 _ (hs.1 q hT) hc).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  unfold ExpansionState.weights ExpansionState.bundle Model.utility
  rw [Finset.sum_insert hn,Finset.sum_biUnion (Apart.pair hd (hs.1 q))]
  rfl

def bare (I : Model Agent Item) (s : ExpansionState Agent Item D) (q : Fin D.k) :
    Agent → Fin D.k → ℝ := fun a p => if p = q then I.value a (D.chore q) else s.weights I D a p

def Guard (I : Model Agent Item) (s : ExpansionState Agent Item D) : Prop :=
  ∀ q, s.attached q = ∅ ∨ V (bare I s q) (s.residualValue I) ≤ OPT (s.weights I D)

theorem rvNonneg (I : Model Agent Item) (s : ExpansionState Agent Item D) (a : Agent) :
    0 ≤ s.residualValue I a := Finset.sum_nonneg fun _ h => (Finset.mem_filter.mp h).2

theorem rvDrop (I : Model Agent Item) (s t : ExpansionState Agent Item D)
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

theorem guardStep (I : Model Agent Item) (hd : Apart D.P ∅ (Finset.univ.image D.chore))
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

theorem attachment (I : Model Agent Item) (D : ExpansionInput Agent Item)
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

theorem terminalExists (I : Model Agent Item) (D : ExpansionInput Agent Item)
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

def Layout (s : ExpansionState Agent Item D) : Prop :=
  Safe s ∧ (∀ q r, q ≠ r → Disjoint (s.attached q) (s.attached r)) ∧
    ∀ S ∈ D.P, S ∈ s.residual ∨ ∃ q, S ∈ s.attached q

theorem layoutReach {I : Model Agent Item} {s : ExpansionState Agent Item D}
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

theorem terminalFacts (I : Model Agent Item) (s : ExpansionState Agent Item D)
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

variable {Agent : Type} [Fintype Agent] [Nonempty Agent]
variable [DecidableEq Agent]
variable {Item : Type} [Fintype Item] [DecidableEq Item]

def gain (d : Agent → Agent → ℝ) (i : Agent) : List Agent → ℝ
  | [] => 0
  | j :: l => d i j + gain d j l

theorem gainSplit (d : Agent → Agent → ℝ) (i j : Agent) (l t : List Agent) :
    gain d i (l ++ j :: t) = gain d i (l ++ [j]) + gain d j t := by
  induction l generalizing i with
  | nil => simp [gain]
  | cons a l ih => simp [gain,ih,add_assoc]

theorem gainCycle (d : Agent → Agent → ℝ) (hz : ∀ i, d i i = 0)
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

theorem prices (u : Agent → Agent → ℝ)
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

def region (Z : Finset Item) (P : Finset (Finset Item)) := Z ∪ P.biUnion id

def Plain (P : Finset (Finset Item)) (Z : Finset Item) : Prop :=
  (∀ g : Item, ∀ S ∈ P, g ∈ S → ∀ T ∈ P, g ∈ T → S = T) ∧
  (∀ g ∈ Z, ∀ S ∈ P, g ∉ S)

def Obj (Z : Finset Item) (P : Finset (Finset Item)) (T : Finset Item) : Prop :=
  ∃ c ∈ Z, ∃ U ⊆ P, T = insert c (U.biUnion id)

def Parts (R : Finset Item) (X : Agent → Finset Item) : Prop :=
  (∀ i, X i ⊆ R) ∧ (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧ ∀ g ∈ R, ∃ i, g ∈ X i

def Efficient (I : Model Agent Item) (X : Agent → Finset Item) : Prop :=
  ∀ σ : Equiv.Perm Agent, ∑ i, I.utility i (X (σ i)) ≤ ∑ i, I.utility i (X i)

def Accept (I : Model Agent Item) (X : Agent → Finset Item) : Prop :=
  ∀ i j, I.utility i (X j) ≤ I.utility i (X i) ∨
    ∃ g ∈ X i ∪ X j, I.utility i ((X j).erase g) ≤ I.utility i ((X i).erase g)

theorem finish (I : Model Agent Item) (X : Agent → Finset Item)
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

def Legal (I : Model Agent Item) (Z : Finset Item) (P : Finset (Finset Item)) : Prop :=
  Plain P Z ∧ (∀ S ∈ P, Bundles.IsMetaGood I S) ∧ (∀ T, Obj Z P T → ∀ i, I.utility i T < 0)

theorem objSub {Z : Finset Item} {P : Finset (Finset Item)} {T : Finset Item}
    (h : Obj Z P T) : T ⊆ region Z P := by
  obtain ⟨c,hc,U,hU,rfl⟩ := h
  intro g hg
  rcases Finset.mem_insert.mp hg with rfl | h
  · exact Finset.mem_union_left _ hc
  · obtain ⟨S,hS,hg⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨S,hU hS,hg⟩)

def Row (Z : Finset Item) (P : Finset (Finset Item)) (q : ℕ) (X : Agent → Finset Item) : Prop :=
  (∀ i, X i = ∅ ∨ Obj Z P (X i)) ∧ (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧
    (Finset.univ.filter fun i => X i ≠ ∅).card = q

theorem rowExists (Z : Finset Item) (P : Finset (Finset Item)) (q : ℕ)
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

def BestRow (I : Model Agent Item) (Z : Finset Item) (P : Finset (Finset Item))
    (q : ℕ) (X : Agent → Finset Item) : Prop :=
  Row Z P q X ∧ ∀ Y, Row Z P q Y →
    (∑ i, I.utility i (Y i)) ≤ ∑ i, I.utility i (X i) ∧
    ((∑ i, I.utility i (Y i)) = ∑ i, I.utility i (X i) → (∑ i, (Y i).card) ≤ ∑ i, (X i).card)

theorem bestExists (I : Model Agent Item) (Z : Finset Item) (P : Finset (Finset Item))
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

theorem efficientRow (h : BestRow I Z P q X) : Efficient I X := by
  intro σ
  refine (h.2 (fun i => X (σ i)) ⟨fun i => h.1.1 _,
    fun i j ne => h.1.2.1 _ _ (σ.injective.ne ne),?_⟩).1
  rw [← h.1.2.2]
  apply Finset.card_bij (fun i _ => σ i)
  · simp
  · exact fun _ _ _ _ e => σ.injective e
  · intro j hj; exact ⟨σ.symm j,by simpa using hj,σ.apply_symm_apply _⟩

theorem betterRow (h : BestRow I Z P q X) (i : Agent) (hi : X i ≠ ∅)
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

def leftZ (Z : Finset Item) (X : Agent → Finset Item) := Z.filter fun c => ∀ i, c ∉ X i
def leftP (P : Finset (Finset Item)) (X : Agent → Finset Item) :=
  P.filter fun S => ∀ i, Disjoint S (X i)

theorem legalSub (h : Legal I Z P) {Z' : Finset Item} {P' : Finset (Finset Item)}
    (hz : Z' ⊆ Z) (hp : P' ⊆ P) : Legal I Z' P' := by
  refine ⟨⟨fun g S hs hg T ht hg' => h.1.1 g S (hp hs) hg T (hp ht) hg',
    fun g hg S hs => h.1.2 g (hz hg) S (hp hs)⟩,fun S hs => h.2.1 S (hp hs),?_⟩
  rintro _ ⟨c,hc,U,hU,rfl⟩
  exact h.2.2 _ ⟨c,hz hc,U,hU.trans hp,rfl⟩

theorem rowCard (h : Row Z P q X) (hp : Plain P Z) : (leftZ Z X).card = Z.card - q := by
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

theorem rowRegion (h : Row Z P q X) (hp : Plain P Z) :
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

theorem allReal (h : Row Z P (Fintype.card Agent) X) (i : Agent) : X i ≠ ∅ :=
  (Finset.card_filter_eq_iff.mp (h.2.2.trans Finset.card_univ.symm)) i (Finset.mem_univ _)

theorem rowLast (h : BestRow I Z P q X) (hp : Legal I Z P)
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

theorem rowRemove (h : BestRow I Z P q X) (hp : Legal I Z P) (i : Agent) (hi : X i ≠ ∅) :
    ∃ c ∈ X i, 0 ≤ I.utility i ((X i).erase c) := by
  obtain ⟨c,hc,U,hU,he⟩ := (h.1.1 i).resolve_left hi
  have hci : c ∈ X i := by rw [he]; simp
  have b := (betterRow h i hi {c} ⟨c,hc,∅,Finset.empty_subset _,by simp⟩
    (fun j ne => (h.1.2.1 i j ne).mono_left (Finset.singleton_subset_iff.mpr hci))).1
  simp only [Model.utility,Finset.sum_singleton] at b
  exact ⟨c,hci,by unfold Model.utility; linarith [Finset.sum_erase_add (X i) (I.value i) hci]⟩

def Shift (I : Model Agent Item) (Z : Finset Item) (P : Finset (Finset Item))
    (A : Agent → Finset Item) : Prop := ∀ i j, ∃ g ∈ A i, ∃ T, Obj Z P T ∧
      I.utility i (A j) ≤ I.utility i ((A i).erase g) + I.utility i T

theorem combineRows (h : BestRow I Z P q X) (hp : Legal I Z P)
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

theorem packRows (I : Model Agent Item) (Z : Finset Item) (P : Finset (Finset Item))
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

def BlockFamily (I : Model Agent Item) (P : Finset (Finset Item)) : Prop :=
  (∀ g, ∀ S ∈ P, g ∈ S → ∀ T ∈ P, g ∈ T → S = T) ∧ ∀ S ∈ P, Bundles.IsMetaGood I S

theorem decompose (I : Model Agent Item) :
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

def Allowed (P : Finset (Finset Item)) (X : Agent → Finset Item) : Prop :=
  (∀ i, X i = ∅ ∨ X i ∈ P) ∧ (∀ i j, i ≠ j → Disjoint (X i) (X j))

theorem pickGoods (I : Model Agent Item) (P : Finset (Finset Item)) (hP : P.Nonempty)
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

def PositivePack (I : Model Agent Item) (P : Finset (Finset Item))
    (Y : Agent → Finset Item) : Prop :=
  Parts (P.biUnion id) Y ∧ Efficient I Y ∧ (∀ i, 0 ≤ I.utility i (Y i)) ∧
  (∀ i, (∀ S ∈ P, I.utility i S < 0) → Y i = ∅ ∧ ∀ j, I.utility i (Y j) ≤ 0) ∧
  ∀ i j, Y j = ∅ ∨ ∃ S ∈ P, S ⊆ Y j ∧
    I.utility i (Y j) ≤ I.utility i (Y i) + I.utility i S

theorem packGoods (I : Model Agent Item) (P : Finset (Finset Item))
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

theorem acceptGoods {Y : Agent → Finset Item} (h : PositivePack I P Y)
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

theorem efficientChores (I : Model Agent Item) (s : ExpansionState Agent Item D)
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

theorem joinSmall (I : Model Agent Item) (D : ExpansionInput Agent Item)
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

end MixedEFM.Alg

end


-- ===== MathVariants =====

open MixedEFM
noncomputable section

namespace MixedEFM.Alg

variable {Agent : Type} [Fintype Agent] [Nonempty Agent] [DecidableEq Agent]
variable {Item : Type} [Fintype Item] [DecidableEq Item]
variable {I : Model Agent Item} {Z : Finset Item} {P : Finset (Finset Item)}
  {q : ℕ} {X : Agent → Finset Item}

theorem finishOf (I : Model Agent Item) (A : Allocation Agent Item) (X : Agent → Finset Item)
    (h : ∀ i, A.bundle i = X i) (he : Efficient I X) (ha : Accept I X) :
    Fairness.EF1 I A ∧ Fairness.EnvyFreeable I A := by
  refine ⟨?_,?_⟩
  · intro i j; unfold Fairness.EF1Toward; rw [h,h]; exact ha i j
  · unfold Fairness.EnvyFreeable
    simp_rw [h]
    exact prices (fun i j => I.utility i (X j)) he

def LexBest (I : Model Agent Item) (P : Finset (Finset Item)) (X : Agent → Finset Item) : Prop :=
  Allowed P X ∧ ∀ Y, Allowed P Y →
    (∑ i, I.utility i (Y i)) < ∑ i, I.utility i (X i) ∨
    ((∑ i, I.utility i (Y i)) = ∑ i, I.utility i (X i) ∧ (∑ i, (Y i).card) ≤ ∑ i, (X i).card)

theorem pickGoodsOf (I : Model Agent Item) (P : Finset (Finset Item)) (hP : P.Nonempty)
    (hp : BlockFamily I P) (X : Agent → Finset Item) (hX : LexBest I P X) :
    Efficient I X ∧ (∃ i, X i ∈ P) ∧ (∀ i, 0 ≤ I.utility i (X i)) ∧
      ∀ i S, S ∈ P → (∀ j, S ≠ X j) → I.utility i S ≤ I.utility i (X i) := by
  classical
  let u := fun Y : Agent → Finset Item => ∑ i, I.utility i (Y i)
  obtain ⟨⟨h0,h1⟩,hb⟩ := hX
  have better (Y : Agent → Finset Item) (hy : Allowed P Y) :
      u Y ≤ u X ∧ (u Y = u X → (∑ i, (Y i).card) ≤ ∑ i, (X i).card) := by
    rcases hb Y hy with h | ⟨h,h'⟩
    · exact ⟨h.le, fun e => absurd e (ne_of_lt h)⟩
    · exact ⟨h.le, fun _ => h'⟩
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
  refine ⟨?_,?_,?_,?_⟩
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


theorem packStep (I : Model Agent Item) (P : Finset (Finset Item)) (hp : BlockFamily I P)
    (X : Agent → Finset Item) (h0 : ∀ i, X i = ∅ ∨ X i ∈ P) (h1 : ∀ i j, i ≠ j → Disjoint (X i) (X j))
    (he : Efficient I X) (hn : ∀ i, 0 ≤ I.utility i (X i))
    (hbest : ∀ i S, S ∈ P → (∀ j, S ≠ X j) → I.utility i S ≤ I.utility i (X i))
    (Y : Agent → Finset Item) (hY : PositivePack I (P.filter fun S => ∀ j, S ≠ X j) Y) :
    PositivePack I P (fun i => X i ∪ Y i) := by
  classical
  let Q := P.filter fun S => ∀ j, S ≠ X j
  have hsub : Q ⊆ P := Finset.filter_subset _ _
  obtain ⟨hy,heY,hnY,hneg,hshift⟩ := hY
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
  show PositivePack I P A
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_⟩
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

theorem packEmpty (I : Model Agent Item) (P : Finset (Finset Item)) (hP : P = ∅) :
    PositivePack I P (fun _ => ∅) := by
  subst hP
  simp [PositivePack,Parts,Efficient,Model.utility]

def RowsOK (I : Model Agent Item) (Z : Finset Item) (P : Finset (Finset Item)) (X : Agent → Finset Item) : Prop :=
  Parts (region Z P) X ∧ Efficient I X ∧ Accept I X ∧
    (Fintype.card Agent ≤ Z.card → Fintype.card Agent ∣ Z.card → Shift I Z P X)

def rowQ (n z : ℕ) : ℕ := if z ≤ n then z else if n ∣ z then n else z % n

theorem rowsLast (hp : Legal I Z P) (hlarge : Fintype.card Agent ≤ Z.card ∨ P = ∅)
    (hsmall : Z.card ≤ Fintype.card Agent) (h : BestRow I Z P Z.card X) : RowsOK I Z P X := by
  classical
  let n := Fintype.card Agent
  have hz : leftZ Z X = ∅ := Finset.card_eq_zero.mp (by rw [rowCard h.1 hp.1,Nat.sub_self])
  have hb : leftP P X = ∅ := rowLast h hp (hlarge.imp_left (fun he => le_antisymm hsmall he))
  obtain ⟨hsub,_,_,hcov⟩ := rowRegion h.1 hp.1
  have part : Parts (region Z P) X := by
    refine ⟨hsub,h.1.2.1,?_⟩
    intro g hg
    simpa [hz,hb,region] using hcov g hg
  refine ⟨part,efficientRow h,?_,?_⟩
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
    have hfull : Row Z P n X := by
      have e := le_antisymm hsmall hl
      show Row Z P (Fintype.card Agent) X
      rw [← e]; exact h.1
    obtain ⟨c,hc,hv⟩ := rowRemove h hp i (allReal hfull i)
    exact ⟨c,hc,X j,(h.1.1 j).resolve_left (allReal hfull j),le_add_of_nonneg_left hv⟩

theorem rowQ_facts (n z : ℕ) (hn : 0 < n) (hbig : ¬ z ≤ n) :
    0 < rowQ n z ∧ rowQ n z ≤ n ∧ n ≤ z - rowQ n z ∧ n ∣ z - rowQ n z := by
  unfold rowQ; rw [if_neg hbig]
  split
  next hd =>
    have h := Nat.dvd_sub hd (dvd_refl n)
    have hp' : 0 < z - n := by omega
    exact ⟨hn,le_rfl,Nat.le_of_dvd hp' h,h⟩
  next hd =>
    have h1 := Nat.mod_lt z hn
    have h2 : z % n ≠ 0 := fun e => hd (Nat.dvd_of_mod_eq_zero e)
    have h3 : z - z % n = n * (z / n) := by
      have := Nat.mod_add_div z n; omega
    rw [h3]
    exact ⟨by omega,h1.le, Nat.le_of_dvd (by omega) (dvd_mul_right _ _),dvd_mul_right _ _⟩

theorem rowsLeft (hp : Legal I Z P) (hbig : ¬ Z.card ≤ Fintype.card Agent)
    (h : BestRow I Z P (rowQ (Fintype.card Agent) Z.card) X) :
    Legal I (leftZ Z X) (leftP P X) ∧ Fintype.card Agent ≤ (leftZ Z X).card ∧
      Fintype.card Agent ∣ (leftZ Z X).card := by
  have hq := rowQ_facts (Fintype.card Agent) Z.card Fintype.card_pos hbig
  have heq := rowCard h.1 hp.1
  exact ⟨legalSub hp (Finset.filter_subset _ _) (Finset.filter_subset _ _),
    by rw [heq]; exact hq.2.2.1, by rw [heq]; exact hq.2.2.2⟩

theorem rowsStep (hp : Legal I Z P) (hbig : ¬ Z.card ≤ Fintype.card Agent)
    (h : BestRow I Z P (rowQ (Fintype.card Agent) Z.card) X)
    {Y : Agent → Finset Item} (hy : RowsOK I (leftZ Z X) (leftP P X) Y) :
    RowsOK I Z P (fun i => X i ∪ Y i) := by
  obtain ⟨hs,hl,hdiv⟩ := rowsLeft hp hbig h
  obtain ⟨hy,he,_,hshift⟩ := hy
  obtain ⟨hpart,heff,hacc,hsh⟩ := combineRows h hp hy he (hshift hl hdiv)
  refine ⟨hpart,heff,hacc,fun _ hd => hsh ?_⟩
  simp only [rowQ, if_neg hbig, if_pos hd]

section
variable {D : ExpansionInput Agent Item}
theorem joinSmallY (I : Model Agent Item) (D : ExpansionInput Agent Item)
    (hc : Function.Injective D.chore) (hz : Finset.univ.image D.chore = Z)
    (hp : Legal I Z D.P) (hmin : ∀ S ∈ D.P, Bundles.GoodMinimal I S)
    (s : ExpansionState Agent Item D) (F : CoverMatching D.k Agent)
    (hout : Algorithm7Output I D s F) (Y : Agent → Finset Item)
    (hy : PositivePack I s.residual Y) :
    ∃ A : Agent → Finset Item, (∀ q, A (F.recipient q) = s.bundle D q) ∧
      (∀ i, (¬ ∃ q, F.recipient q = i) → A i = Y i) ∧
      Parts (region Z D.P) A ∧ Efficient I A ∧ Accept I A := by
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
  refine ⟨A,matched,unmatched,part,?_,?_⟩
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

end

end MixedEFM.Alg

end


-- ===== AlgDefs =====

open Turing.MultiTapeTM

namespace MixedEFM.PolyAlg

abbrev Mat := List (List ℚ)

def nA (V : Mat) : ℕ := V.length
def mI (V : Mat) : ℕ := (V.headD []).length
def val (V : Mat) (i g : ℕ) : ℚ := (V.getD i []).getD g 0
def lg (lab : List ℕ) (g : ℕ) : ℕ := lab.getD g 0

/-- utility of agent `i` for the label class `b` -/
def uL (V : Mat) (lab : List ℕ) (i b : ℕ) : ℚ :=
  ((List.range (mI V)).map (fun g => if lg lab g = b then val V i g else 0)).sum
/-- size of the label class `b` -/
def cL (V : Mat) (lab : List ℕ) (b : ℕ) : ℕ :=
  ((List.range (mI V)).filter (fun g => lg lab g = b)).length
/-- block labels `1..m` -/
def labs (V : Mat) : List ℕ := (List.range (mI V)).map (· + 1)

/-- initial labels: subjective goods are singleton blocks, objective chores get label 0 -/
def lab0 (V : Mat) : List ℕ :=
  (List.range (mI V)).map (fun g =>
    if (List.range (nA V)).any (fun i => decide (0 ≤ val V i g)) then g + 1 else 0)

/-- nonempty blocks agent `i` values non-negatively -/
def nnL (V : Mat) (lab : List ℕ) (i : ℕ) : List ℕ :=
  (labs V).filter (fun b => decide (0 < cL V lab b) && decide (0 ≤ uL V lab i b))

def relabel (lab : List ℕ) (old new : ℕ) : List ℕ := lab.map (fun x => if x = old then new else x)

def mergeStep (V : Mat) (lab : List ℕ) : List ℕ :=
  let c := ((List.range (nA V)).map (nnL V lab)).filter (fun l => decide (2 ≤ l.length))
  if c.isEmpty then lab else relabel lab ((c.headD []).getD 1 0) ((c.headD []).getD 0 0)

def absPairs (V : Mat) (lab : List ℕ) : List (ℕ × ℕ) :=
  (List.range (mI V)).flatMap (fun c => if lg lab c = 0 then
    (List.range (nA V)).flatMap (fun i =>
      ((nnL V lab i).filter (fun b => decide (0 ≤ val V i c + uL V lab i b))).map (fun b => (c, b)))
    else [])

def setAt (lab : List ℕ) (m c b : ℕ) : List ℕ := (List.range m).map (fun g => if g = c then b else lg lab g)

def absStep (V : Mat) (lab : List ℕ) : List ℕ :=
  let ps := absPairs V lab
  if ps.isEmpty then lab else setAt lab (mI V) (ps.headD (0, 0)).1 (ps.headD (0, 0)).2

def lab2 (V : Mat) : List ℕ := (mergeStep V)^[mI V] (lab0 V)
def lab3 (V : Mat) : List ℕ := (absStep V)^[mI V] (lab2 V)

end MixedEFM.PolyAlg


-- ===== AlgBase =====

open MixedEFM MixedEFM.Alg

namespace MixedEFM.PolyAlg

theorem sum_range_fin (f : ℕ → ℚ) : ∀ m, ((List.range m).map f).sum = ∑ g : Fin m, f g
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_range_fin f m, Fin.sum_univ_castSucc]
    simp

theorem len_filter_fin (p : ℕ → Bool) : ∀ m,
    ((List.range m).filter p).length = (Finset.univ.filter (fun g : Fin m => p g = true)).card
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.filter_append, List.length_append, len_filter_fin p m,
      Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
    by_cases h : p m <;> simp [h, List.filter]

section
variable {n m : ℕ} (v : Fin n → Fin m → ℚ)

def VM : Mat := List.ofFn fun i => List.ofFn (v i)
def Mo : Model (Fin n) (Fin m) := ⟨fun i g => (v i g : ℝ)⟩

theorem nA_VM : nA (VM v) = n := by simp [nA, VM]

theorem mI_VM (hn : 0 < n) : mI (VM v) = m := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp [mI, VM, List.ofFn_succ]

theorem val_VM (i : Fin n) (g : Fin m) : val (VM v) i g = v i g := by
  simp [val, VM]

def blk (lab : List ℕ) (b : ℕ) : Finset (Fin m) := Finset.univ.filter (fun g => lg lab g = b)

theorem uL_VM (hn : 0 < n) (lab : List ℕ) (i : Fin n) (b : ℕ) :
    uL (VM v) lab i b = ∑ g ∈ blk (m := m) lab b, v i g := by
  rw [uL, mI_VM v hn, sum_range_fin, blk, Finset.sum_filter]
  refine Finset.sum_congr rfl fun g _ => ?_
  split <;> simp [val_VM]

theorem uL_real (hn : 0 < n) (lab : List ℕ) (i : Fin n) (b : ℕ) :
    ((uL (VM v) lab i b : ℚ) : ℝ) = (Mo v).utility i (blk lab b) := by
  rw [uL_VM v hn]; simp [Model.utility, Mo]

theorem cL_VM (hn : 0 < n) (lab : List ℕ) (b : ℕ) : cL (VM v) lab b = (blk (m := m) lab b).card := by
  rw [cL, mI_VM v hn, len_filter_fin]; simp [blk]

end

end MixedEFM.PolyAlg


-- ===== Phase1 =====

open MixedEFM MixedEFM.Alg

namespace MixedEFM.PolyAlg

/-- Generic termination: a measure that strictly drops on every non-final step. -/
theorem iter_done {α : Type} (f : α → α) (Inv Done : α → Prop) (μ : α → ℕ)
    (hInv : ∀ x, Inv x → Inv (f x)) (hfix : ∀ x, Inv x → Done x → f x = x)
    (hdec : ∀ x, Inv x → ¬ Done x → μ (f x) < μ x) :
    ∀ k x, Inv x → μ x ≤ k → Inv (f^[k] x) ∧ Done (f^[k] x) := by
  intro k
  induction k with
  | zero =>
    intro x hx hμ
    refine ⟨hx, ?_⟩
    by_contra hd
    have := hdec x hx hd; omega
  | succ k ih =>
    intro x hx hμ
    by_cases hd : Done x
    · rw [Function.iterate_fixed (hfix x hx hd)]; exact ⟨hx, hd⟩
    · rw [Function.iterate_succ_apply]
      exact ih (f x) (hInv x hx) (by have := hdec x hx hd; omega)


theorem filter_len_mono {α : Type} (l : List α) (p q : α → Bool) (h : ∀ a ∈ l, p a = true → q a = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := h a List.mem_cons_self
    simp only [List.filter_cons]
    by_cases hp : p a <;> by_cases hq : q a <;> simp [hp, hq] <;> simp_all <;> omega

theorem lg_map (lab : List ℕ) (f : ℕ → ℕ) (g : ℕ) (hg : g < lab.length) :
    lg (lab.map f) g = f (lg lab g) := by
  simp [lg, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hg]

theorem len_setAt (lab : List ℕ) (m c b : ℕ) : (setAt lab m c b).length = m := by simp [setAt]

theorem lg_setAt (lab : List ℕ) (m c b g : ℕ) (hg : g < m) :
    lg (setAt lab m c b) g = if g = c then b else lg lab g := by
  simp [setAt, lg, List.getD_eq_getElem?_getD, List.getElem?_map, hg]

section
variable {n m : ℕ} (v : Fin n → Fin m → ℚ)

def LabOK (lab : List ℕ) : Prop := lab.length = m ∧ ∀ g : Fin m, lg lab g ≤ m
def ChoreZ (lab : List ℕ) : Prop := ∀ g : Fin m, lg lab g = 0 → ∀ i, v i g < 0
def MetaOK (lab : List ℕ) : Prop :=
  ∀ b, 0 < b → (blk (m := m) lab b).Nonempty → ∃ i, 0 ≤ ∑ g ∈ blk (m := m) lab b, v i g
def Inv1 (lab : List ℕ) : Prop := LabOK (m := m) lab ∧ ChoreZ v lab ∧ MetaOK v lab

def Zs (lab : List ℕ) : Finset (Fin m) := blk lab 0
def Ps (lab : List ℕ) : Finset (Finset (Fin m)) :=
  ((Finset.Icc 1 m).filter (fun b => (blk (m := m) lab b).Nonempty)).image (blk lab)

end

section
variable {m : ℕ}

theorem mem_Ps (lab : List ℕ) (S : Finset (Fin m)) :
    S ∈ Ps lab ↔ ∃ b, (1 ≤ b ∧ b ≤ m) ∧ (blk (m := m) lab b).Nonempty ∧ blk lab b = S := by
  simp [Ps, and_assoc]

theorem plain_Ps (lab : List ℕ) : Plain (Ps (m := m) lab) (Zs lab) := by
  constructor
  · intro g S hS hg T hT hg'
    rw [mem_Ps] at hS hT
    obtain ⟨b, -, -, rfl⟩ := hS
    obtain ⟨b', -, -, rfl⟩ := hT
    simp only [blk, Finset.mem_filter, Finset.mem_univ, true_and] at hg hg'
    rw [← hg, ← hg']
  · intro g hg S hS hgS
    rw [mem_Ps] at hS
    obtain ⟨b, hb, -, rfl⟩ := hS
    simp only [Zs, blk, Finset.mem_filter, Finset.mem_univ, true_and] at hg hgS
    omega

theorem mem_blk (l : List ℕ) (y : ℕ) (g : Fin m) : g ∈ blk (m := m) l y ↔ lg l g = y := by
  simp [blk]

theorem lg_relabel (lab : List ℕ) (hL : LabOK (m := m) lab) (b1 b2 : ℕ) (g : Fin m) :
    lg (relabel lab b2 b1) g = if lg lab g = b2 then b1 else lg lab g := by
  have hg : (g : ℕ) < lab.length := by rw [hL.1]; exact g.2
  rw [relabel, lg_map lab _ g hg]

theorem blk_relabel (lab : List ℕ) (hL : LabOK (m := m) lab) (b1 b2 x : ℕ) (hne : b1 ≠ b2) :
    blk (m := m) (relabel lab b2 b1) x =
      if x = b1 then blk lab b1 ∪ blk lab b2 else if x = b2 then ∅ else blk lab x := by
  ext g
  rw [mem_blk, lg_relabel lab hL]
  by_cases h1 : x = b1
  · subst h1
    rw [if_pos rfl, Finset.mem_union, mem_blk, mem_blk]
    by_cases h : lg lab g = b2
    · rw [if_pos h]; simp [h]
    · rw [if_neg h]; simp [h]
  · rw [if_neg h1]
    by_cases h2 : x = b2
    · subst h2
      rw [if_pos rfl]
      simp only [Finset.notMem_empty, iff_false]
      by_cases h : lg lab g = x
      · rw [if_pos h]; exact fun e => h1 e.symm
      · rw [if_neg h]; exact h
    · rw [if_neg h2, mem_blk]
      by_cases h : lg lab g = b2
      · rw [if_pos h]; constructor
        · intro e; exact absurd e.symm h1
        · intro e; exact absurd (e.symm.trans h) h2
      · rw [if_neg h]

theorem region_univ (lab : List ℕ) (hL : LabOK (m := m) lab) : region (Zs (m := m) lab) (Ps lab) = Finset.univ := by
  ext g
  simp only [region, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, iff_true, id]
  by_cases h : lg lab g = 0
  · left; simp [Zs, blk, h]
  · right
    refine ⟨blk lab (lg lab g), ?_, by simp [blk]⟩
    rw [mem_Ps]
    exact ⟨lg lab g, ⟨by omega, hL.2 g⟩, ⟨g, by simp [blk]⟩, rfl⟩

end

section
variable {n m : ℕ} (v : Fin n → Fin m → ℚ)

variable (hn : 0 < n)
include hn

theorem mem_labs (b : ℕ) : b ∈ labs (VM v) ↔ 1 ≤ b ∧ b ≤ m := by
  simp only [labs, mI_VM v hn, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩; omega
  · intro h; exact ⟨b - 1, by omega, by omega⟩

theorem mem_nnL (lab : List ℕ) (i : Fin n) (b : ℕ) :
    b ∈ nnL (VM v) lab i ↔ (1 ≤ b ∧ b ≤ m) ∧ (blk (m := m) lab b).Nonempty ∧
      0 ≤ ∑ g ∈ blk (m := m) lab b, v i g := by
  simp only [nnL, List.mem_filter, mem_labs v hn, Bool.and_eq_true, decide_eq_true_eq,
    cL_VM v hn, uL_VM v hn, Finset.card_pos]

theorem nodup_nnL (lab : List ℕ) (i : ℕ) : (nnL (VM v) lab i).Nodup := by
  apply List.Nodup.filter
  simp only [labs]
  exact (List.nodup_range).map (fun a b h => by omega)

theorem mem_absPairs (lab : List ℕ) (c b : ℕ) :
    (c, b) ∈ absPairs (VM v) lab ↔ c < m ∧ lg lab c = 0 ∧ ∃ i < n, b ∈ nnL (VM v) lab i ∧
      0 ≤ val (VM v) i c + uL (VM v) lab i b := by
  simp only [absPairs, List.mem_flatMap, List.mem_range, mI_VM v hn, nA_VM]
  constructor
  · rintro ⟨c', hc', hmem⟩
    split at hmem
    · simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
        decide_eq_true_eq, Prod.mk.injEq] at hmem
      obtain ⟨i, hi, b', ⟨hb', hv⟩, rfl, rfl⟩ := hmem
      exact ⟨hc', by assumption, i, hi, hb', hv⟩
    · simp at hmem
  · rintro ⟨hc, hz, i, hi, hb, hv⟩
    refine ⟨c, hc, ?_⟩
    rw [if_pos hz]
    simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
        decide_eq_true_eq, Prod.mk.injEq]
    exact ⟨i, hi, b, ⟨hb, hv⟩, by simp⟩

theorem legal_of (lab : List ℕ) (hI : Inv1 v lab) (hone : ∀ i : Fin n, (nnL (VM v) lab i).length ≤ 1)
    (hno : absPairs (VM v) lab = []) : Legal (Mo v) (Zs lab) (Ps lab) := by
  have hplain := plain_Ps (m := m) lab
  refine ⟨hplain, ?_, ?_⟩
  · intro S hS
    rw [mem_Ps] at hS
    obtain ⟨b, hb, hne, rfl⟩ := hS
    obtain ⟨i, hi⟩ := hI.2.2 b (by omega) hne
    exact ⟨hne, i, by simp only [Model.utility, Mo]; exact_mod_cast hi⟩
  · rintro T ⟨c, hc, U, hU, rfl⟩ i
    have hcZ : lg lab c = 0 := by simpa [Zs, blk] using hc
    have hvc : v i c < 0 := hI.2.1 c hcZ i
    have hnot : c ∉ U.biUnion id := by
      intro h
      obtain ⟨S, hS, hcS⟩ := Finset.mem_biUnion.mp h
      exact hplain.2 c hc S (hU hS) hcS
    have hdisj : Set.PairwiseDisjoint (U : Set (Finset (Fin m))) id := by
      intro S hS T hT ne
      exact Finset.disjoint_left.mpr fun g h1 h2 => ne (hplain.1 g S (hU hS) h1 T (hU hT) h2)
    let f : Finset (Fin m) → ℝ := fun S => ∑ g ∈ S, ((v i g : ℚ) : ℝ)
    have hT : (Mo v).utility i (insert c (U.biUnion id)) = (v i c : ℝ) + ∑ S ∈ U, f S := by
      simp only [Model.utility, Mo]
      rw [Finset.sum_insert hnot, Finset.sum_biUnion hdisj]; rfl
    rw [hT]
    -- the non-negative part of U
    have hsplit : ∑ S ∈ U, f S ≤ ∑ S ∈ U.filter (fun S => 0 ≤ f S), f S := by
      rw [← Finset.sum_filter_add_sum_filter_not U (fun S => 0 ≤ f S)]
      have : ∑ S ∈ U.filter (fun S => ¬ 0 ≤ f S), f S ≤ 0 :=
        Finset.sum_nonpos fun S hS => (le_of_lt (not_le.mp (Finset.mem_filter.mp hS).2))
      linarith
    have hsub : ∀ S ∈ U.filter (fun S => 0 ≤ f S), ∃ b, b ∈ nnL (VM v) lab i ∧ S = blk lab b := by
      intro S hS
      obtain ⟨hSU, hf⟩ := Finset.mem_filter.mp hS
      obtain ⟨b, hb, hne, rfl⟩ := (mem_Ps lab S).mp (hU hSU)
      refine ⟨b, (mem_nnL v hn lab i b).mpr ⟨hb, hne, ?_⟩, rfl⟩
      have : (0 : ℝ) ≤ ((∑ g ∈ blk lab b, v i g : ℚ) : ℝ) := by push_cast; exact hf
      exact_mod_cast this
    have hlen := hone i
    rcases hl : nnL (VM v) lab i with _ | ⟨b, _ | ⟨b', l⟩⟩
    · have hempty : U.filter (fun S => 0 ≤ f S) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro S hS
        obtain ⟨b, hb, -⟩ := hsub S hS
        rw [hl] at hb; simp at hb
      rw [hempty, Finset.sum_empty] at hsplit
      have : (v i c : ℝ) < 0 := by exact_mod_cast hvc
      linarith
    · have hbn : b ∈ nnL (VM v) lab i := by rw [hl]; simp
      have hpair : val (VM v) i c + uL (VM v) lab i b < 0 := by
        by_contra hge
        push Not at hge
        have := (mem_absPairs v hn lab c b).mpr ⟨c.2, hcZ, i, i.2, hbn, hge⟩
        rw [hno] at this; simp at this
      rw [val_VM, uL_VM v hn] at hpair
      have hfb : f (blk lab b) = ((∑ g ∈ blk lab b, v i g : ℚ) : ℝ) := by push_cast; rfl
      have hle : ∑ S ∈ U.filter (fun S => 0 ≤ f S), f S ≤ max 0 (f (blk lab b)) := by
        have hss : U.filter (fun S => 0 ≤ f S) ⊆ {blk lab b} := by
          intro S hS
          obtain ⟨b'', hb'', rfl⟩ := hsub S hS
          rw [hl] at hb''; simp only [List.mem_singleton] at hb''; subst hb''; simp
        rcases Finset.subset_singleton_iff.mp hss with h | h
        · rw [h]; simp
        · rw [h, Finset.sum_singleton]; exact le_max_right _ _
      have h1 : (v i c : ℝ) + f (blk lab b) < 0 := by
        rw [hfb]; exact_mod_cast hpair
      have h2 : (v i c : ℝ) < 0 := by exact_mod_cast hvc
      have : (v i c : ℝ) + max 0 (f (blk lab b)) < 0 := by
        rcases le_total 0 (f (blk lab b)) with h | h
        · rw [max_eq_right h]; exact h1
        · rw [max_eq_left h]; linarith
      linarith
    · rw [hl] at hlen; simp at hlen

theorem lg_lab0 (g : Fin m) :
    lg (lab0 (VM v)) g = if ∃ i, 0 ≤ v i g then (g : ℕ) + 1 else 0 := by
  simp only [lab0, lg, mI_VM v hn, nA_VM, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range g.2, Option.map_some, Option.getD_some, List.any_eq_true, List.mem_range,
    decide_eq_true_eq]
  congr 1
  apply propext
  constructor
  · rintro ⟨i, hi, h⟩; exact ⟨⟨i, hi⟩, by rw [val_VM v ⟨i, hi⟩ g] at h; exact h⟩
  · rintro ⟨i, h⟩; exact ⟨i, i.2, by rw [val_VM v i g]; exact h⟩

theorem len_lab0 : (lab0 (VM v)).length = m := by simp [lab0, mI_VM v hn]

theorem inv1_lab0 : Inv1 v (lab0 (VM v)) := by
  refine ⟨⟨len_lab0 v hn, fun g => ?_⟩, fun g hg i => ?_, fun b hb hne => ?_⟩
  · rw [lg_lab0 v hn]; split <;> omega
  · rw [lg_lab0 v hn] at hg
    split at hg
    · omega
    · rename_i h; push Not at h; exact h i
  · obtain ⟨g, hg⟩ := hne
    have hg' : lg (lab0 (VM v)) g = b := by simpa [blk] using hg
    rw [lg_lab0 v hn] at hg'
    split at hg'
    · rename_i h
      obtain ⟨i, hi⟩ := h
      refine ⟨i, ?_⟩
      have hb : blk (m := m) (lab0 (VM v)) b = {g} := by
        ext g'
        simp only [blk, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rw [lg_lab0 v hn]
        constructor
        · intro h'; split at h' <;> [exact Fin.ext (by omega); omega]
        · rintro rfl; rw [if_pos ⟨i, hi⟩]; exact hg'
      rw [hb, Finset.sum_singleton]; exact hi
    · omega

/-! ### merge phase -/

def mergeCands (lab : List ℕ) : List (List ℕ) :=
  ((List.range (nA (VM v))).map (nnL (VM v) lab)).filter (fun l => decide (2 ≤ l.length))

def Mu1 (lab : List ℕ) : ℕ := ((Finset.Icc 1 m).filter (fun b => (blk (m := m) lab b).Nonempty)).card

theorem mergeCands_nil_iff (lab : List ℕ) :
    mergeCands v lab = [] ↔ ∀ i : Fin n, (nnL (VM v) lab i).length ≤ 1 := by
  simp only [mergeCands, List.filter_eq_nil_iff, List.mem_map, List.mem_range, nA_VM,
    decide_eq_true_eq, not_le, forall_exists_index, and_imp]
  constructor
  · intro h i; have := h _ i i.2 rfl; omega
  · rintro h l i hi rfl; have := h ⟨i, hi⟩; change (nnL (VM v) lab i).length ≤ 1 at this; omega

theorem merge_step (lab : List ℕ) (hI : Inv1 v lab) (hc : mergeCands v lab ≠ []) :
    Inv1 v (mergeStep (VM v) lab) ∧ Mu1 (m := m) (mergeStep (VM v) lab) < Mu1 (m := m) lab := by
  obtain ⟨l, hl⟩ : ∃ l, (mergeCands v lab).headD [] = l := ⟨_, rfl⟩
  have hmem : l ∈ mergeCands v lab := by
    rw [← hl]; cases h : mergeCands v lab with
    | nil => exact absurd h hc
    | cons a t => simp
  simp only [mergeCands, List.mem_filter, List.mem_map, List.mem_range, nA_VM,
    decide_eq_true_eq] at hmem
  obtain ⟨⟨i, hi, rfl⟩, hlen⟩ := hmem
  set l := nnL (VM v) lab i with hldef
  have h0 : 0 < l.length := by omega
  have h1 : 1 < l.length := by omega
  have hb1 : l.getD 0 0 = l[0] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0]
  have hb2 : l.getD 1 0 = l[1] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  have hm1 : l[0] ∈ nnL (VM v) lab i := List.getElem_mem h0
  have hm2 : l[1] ∈ nnL (VM v) lab i := List.getElem_mem h1
  rw [mem_nnL v hn lab ⟨i, hi⟩] at hm1 hm2
  have hne : l[0] ≠ l[1] := by
    intro e
    have := (nodup_nnL v hn lab i).getElem_inj_iff.mp e
    omega
  have hstep : mergeStep (VM v) lab = relabel lab l[1] l[0] := by
    have : (mergeCands v lab).isEmpty = false := by
      cases h : mergeCands v lab with
      | nil => exact absurd h hc
      | cons a t => rfl
    simp only [mergeStep]
    rw [show ((List.range (nA (VM v))).map (nnL (VM v) lab)).filter (fun l => decide (2 ≤ l.length))
      = mergeCands v lab from rfl, this, if_neg (by simp), hl, hb1, hb2]
  rw [hstep]
  have hB := fun x => blk_relabel lab hI.1 l[0] l[1] x hne
  refine ⟨⟨⟨by simp [relabel, hI.1.1], fun g => ?_⟩, fun g hg j => ?_, fun b hb hbne => ?_⟩, ?_⟩
  · have hg : (g : ℕ) < lab.length := by rw [hI.1.1]; exact g.2
    rw [relabel, lg_map lab _ g hg]; split
    · exact hm1.1.2
    · exact hI.1.2 g
  · have hg' : (g : ℕ) < lab.length := by rw [hI.1.1]; exact g.2
    rw [relabel, lg_map lab _ g hg'] at hg
    split at hg
    · omega
    · exact hI.2.1 g hg j
  · rw [hB] at hbne ⊢
    split_ifs at hbne ⊢ with e1 e2
    · refine ⟨⟨i, hi⟩, ?_⟩
      have hdis : Disjoint (blk (m := m) lab l[0]) (blk lab l[1]) := by
        rw [Finset.disjoint_left]; intro g h1 h2
        simp only [blk, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2)
      rw [Finset.sum_union hdis]; linarith [hm1.2.2, hm2.2.2]
    · simp at hbne
    · exact hI.2.2 b hb hbne
  · unfold Mu1
    have hsub : (Finset.Icc 1 m).filter (fun b => (blk (m := m) (relabel lab l[1] l[0]) b).Nonempty) =
        ((Finset.Icc 1 m).filter (fun b => (blk (m := m) lab b).Nonempty)).erase l[1] := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_erase, hB]
      split_ifs with e1 e2
      · subst e1
        constructor
        · rintro ⟨hb, -⟩; exact ⟨hne, hb, hm1.2.1⟩
        · rintro ⟨-, hb, -⟩; exact ⟨hb, hm1.2.1.mono Finset.subset_union_left⟩
      · subst e2; simp
      · constructor
        · rintro ⟨hb, h⟩; exact ⟨e2, hb, h⟩
        · rintro ⟨-, hb, h⟩; exact ⟨hb, h⟩
    rw [hsub]
    apply Finset.card_erase_lt_of_mem
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨hm2.1, hm2.2.1⟩

theorem mergeStep_fix (lab : List ℕ) (h : mergeCands v lab = []) : mergeStep (VM v) lab = lab := by
  simp only [mergeStep]
  rw [show ((List.range (nA (VM v))).map (nnL (VM v) lab)).filter (fun l => decide (2 ≤ l.length))
    = mergeCands v lab from rfl, h]
  rfl

theorem mu1_le (lab : List ℕ) : Mu1 (m := m) lab ≤ m := by
  unfold Mu1
  exact (Finset.card_filter_le _ _).trans (by simp)

def OneNN (lab : List ℕ) : Prop := ∀ i : Fin n, (nnL (VM v) lab i).length ≤ 1
def Mu2 (lab : List ℕ) : ℕ := (blk (m := m) lab 0).card

theorem lab2_spec : Inv1 v (lab2 (VM v)) ∧ OneNN v (lab2 (VM v)) := by
  have := iter_done (mergeStep (VM v)) (Inv1 v) (fun lab => mergeCands v lab = []) (Mu1 (m := m))
    (fun x hx => by
      by_cases h : mergeCands v x = []
      · rw [mergeStep_fix v hn x h]; exact hx
      · exact (merge_step v hn x hx h).1)
    (fun x _ h => mergeStep_fix v hn x h)
    (fun x hx h => (merge_step v hn x hx h).2) m (lab0 (VM v)) (inv1_lab0 v hn) (mu1_le hn _)
  rw [lab2, mI_VM v hn]
  exact ⟨this.1, (mergeCands_nil_iff v hn _).mp this.2⟩

theorem abs_step (lab : List ℕ) (hI : Inv1 v lab) (hone : OneNN v lab) (hp : absPairs (VM v) lab ≠ []) :
    Inv1 v (absStep (VM v) lab) ∧ OneNN v (absStep (VM v) lab) ∧
      Mu2 (m := m) (absStep (VM v) lab) < Mu2 (m := m) lab := by
  obtain ⟨⟨c, b⟩, hcb⟩ : ∃ p, (absPairs (VM v) lab).headD (0, 0) = p := ⟨_, rfl⟩
  have hmem : (c, b) ∈ absPairs (VM v) lab := by
    rw [← hcb]; cases h : absPairs (VM v) lab with
    | nil => exact absurd h hp
    | cons a t => simp
  obtain ⟨hc, hz, i, hi, hb, hv⟩ := (mem_absPairs v hn lab c b).mp hmem
  have hbm := (mem_nnL v hn lab ⟨i, hi⟩ b).mp hb
  have hstep : absStep (VM v) lab = setAt lab m c b := by
    have : (absPairs (VM v) lab).isEmpty = false := by
      cases h : absPairs (VM v) lab with
      | nil => exact absurd h hp
      | cons a t => rfl
    simp only [absStep, this, hcb, mI_VM v hn]; rfl
  rw [hstep]
  set c' : Fin m := ⟨c, hc⟩
  have hlg : ∀ g : Fin m, lg (setAt lab m c b) g = if g = c' then b else lg lab g := by
    intro g; rw [lg_setAt lab m c b g g.2]
    congr 1; apply propext; exact ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
  have hb0 : b ≠ 0 := by omega
  have hcz : lg lab c' = 0 := hz
  have hblkb : blk (m := m) (setAt lab m c b) b = insert c' (blk lab b) := by
    ext g; rw [mem_blk, hlg, Finset.mem_insert, mem_blk]
    by_cases h : g = c'
    · subst h; simp
    · rw [if_neg h]; simp [h]
  have hblkx : ∀ x, x ≠ b → x ≠ 0 → blk (m := m) (setAt lab m c b) x = blk lab x := by
    intro x hxb hx0; ext g; rw [mem_blk, hlg, mem_blk]
    by_cases h : g = c'
    · subst h; rw [if_pos rfl, hcz]; constructor <;> intro e <;> omega
    · rw [if_neg h]
  have hblk0 : blk (m := m) (setAt lab m c b) 0 = (blk lab 0).erase c' := by
    ext g; rw [mem_blk, hlg, Finset.mem_erase, mem_blk]
    by_cases h : g = c'
    · subst h; simp [hb0]
    · rw [if_neg h]; simp [h]
  have hcnot : c' ∉ blk (m := m) lab b := by rw [mem_blk, hcz]; omega
  refine ⟨⟨⟨len_setAt _ _ _ _, fun g => ?_⟩, fun g hg j => ?_, fun x hx hne => ?_⟩, fun j => ?_, ?_⟩
  · rw [hlg]; split
    · exact hbm.1.2
    · exact hI.1.2 g
  · rw [hlg] at hg; split at hg
    · omega
    · exact hI.2.1 g hg j
  · by_cases hxb : x = b
    · subst hxb
      refine ⟨⟨i, hi⟩, ?_⟩
      rw [hblkb, Finset.sum_insert hcnot]
      rw [val_VM v ⟨i, hi⟩ c', uL_VM v hn lab ⟨i, hi⟩] at hv
      exact hv
    · rw [hblkx x hxb (by omega)] at hne ⊢
      exact hI.2.2 x hx hne
  · refine le_trans (filter_len_mono (labs (VM v)) _ _ ?_) (hone j)
    intro x hxl hx
    have hx1 := ((mem_labs v hn x).mp hxl).1
    simp only [Bool.and_eq_true, decide_eq_true_eq, cL_VM v hn, uL_VM v hn, Finset.card_pos] at hx ⊢
    by_cases hxb : x = b
    · subst hxb
      refine ⟨hbm.2.1, ?_⟩
      rw [hblkb, Finset.sum_insert hcnot] at hx
      have := hI.2.1 c' hcz j
      linarith [hx.2]
    · rwa [hblkx x hxb (by omega)] at hx
  · unfold Mu2; rw [hblk0]
    exact Finset.card_erase_lt_of_mem (by rw [mem_blk]; exact hcz)

theorem absStep_fix (lab : List ℕ) (h : absPairs (VM v) lab = []) : absStep (VM v) lab = lab := by
  simp [absStep, h]

theorem lab3_spec : Inv1 v (lab3 (VM v)) ∧ OneNN v (lab3 (VM v)) ∧ absPairs (VM v) (lab3 (VM v)) = [] := by
  have h2 := lab2_spec v hn
  have := iter_done (absStep (VM v)) (fun lab => Inv1 v lab ∧ OneNN v lab)
    (fun lab => absPairs (VM v) lab = []) (Mu2 (m := m))
    (fun x hx => by
      by_cases h : absPairs (VM v) x = []
      · rw [absStep_fix v hn x h]; exact hx
      · exact ⟨(abs_step v hn x hx.1 hx.2 h).1, (abs_step v hn x hx.1 hx.2 h).2.1⟩)
    (fun x _ h => absStep_fix v hn x h)
    (fun x hx h => (abs_step v hn x hx.1 hx.2 h).2.2) m (lab2 (VM v)) h2
    (by unfold Mu2; exact (Finset.card_le_univ _).trans (by simp))
  rw [lab3, mI_VM v hn]
  exact ⟨this.1.1, this.1.2, this.2⟩

theorem lab3_legal : Legal (Mo v) (Zs (lab3 (VM v))) (Ps (lab3 (VM v))) :=
  legal_of v hn _ (lab3_spec v hn).1 (lab3_spec v hn).2.1 (lab3_spec v hn).2.2

end

end MixedEFM.PolyAlg


-- ===== Gadget =====

namespace MixedEFM.PolyAlg

open Finset

abbrev Solver := List (List (Option ℚ × ℕ)) → List ℕ

def SolveSpec (solve : Solver) : Prop :=
  ∀ (N : ℕ) (w : Fin N → Fin N → Option ℚ) (c : Fin N → Fin N → ℕ),
    (∃ τ : Equiv.Perm (Fin N), ∀ i, (w i (τ i)).isSome) →
    ∃ σ : Equiv.Perm (Fin N),
      solve (List.ofFn fun i => List.ofFn fun j => (w i j, c i j)) = List.ofFn (fun i => (σ i : ℕ)) ∧
      (∀ i, (w i (σ i)).isSome) ∧ ∀ τ : Equiv.Perm (Fin N), (∀ i, (w i (τ i)).isSome) →
        ∑ i, (w i (τ i)).getD 0 < ∑ i, (w i (σ i)).getD 0 ∨
        (∑ i, (w i (τ i)).getD 0 = ∑ i, (w i (σ i)).getD 0 ∧ ∑ i, c i (τ i) ≤ ∑ i, c i (σ i))

def gmat (N : ℕ) (ent : ℕ → ℕ → Option ℚ × ℕ) : List (List (Option ℚ × ℕ)) :=
  (List.range N).map (fun r => (List.range N).map (fun c => ent r c))

theorem map_range_ofFn {α : Type} (N : ℕ) (f : ℕ → α) :
    (List.range N).map f = List.ofFn (fun i : Fin N => f i) := by
  apply List.ext_getElem <;> simp

def Feas {N : ℕ} (ent : ℕ → ℕ → Option ℚ × ℕ) (τ : Equiv.Perm (Fin N)) : Prop :=
  ∀ i : Fin N, (ent i (τ i)).1.isSome

def GV {N : ℕ} (ent : ℕ → ℕ → Option ℚ × ℕ) (τ : Equiv.Perm (Fin N)) : ℚ :=
  ∑ i : Fin N, (ent i (τ i)).1.getD 0

def GC {N : ℕ} (ent : ℕ → ℕ → Option ℚ × ℕ) (τ : Equiv.Perm (Fin N)) : ℕ :=
  ∑ i : Fin N, (ent i (τ i)).2

theorem gadget_spec {solve : Solver} (hS : SolveSpec solve) (N : ℕ) (ent : ℕ → ℕ → Option ℚ × ℕ)
    (hfeas : ∃ τ : Equiv.Perm (Fin N), Feas ent τ) :
    ∃ σ : Equiv.Perm (Fin N), (∀ i : Fin N, (solve (gmat N ent)).getD i 0 = σ i) ∧ Feas ent σ ∧
      ∀ τ : Equiv.Perm (Fin N), Feas ent τ →
        GV ent τ < GV ent σ ∨ (GV ent τ = GV ent σ ∧ GC ent τ ≤ GC ent σ) := by
  obtain ⟨σ, hsol, hf, hopt⟩ := hS N (fun i j => (ent i j).1) (fun i j => (ent i j).2) hfeas
  have hm : gmat N ent = List.ofFn fun i : Fin N => List.ofFn fun j : Fin N =>
      ((ent i j).1, (ent i j).2) := by
    simp only [gmat, Prod.mk.eta]
    rw [map_range_ofFn]; congr 1; funext i; rw [map_range_ofFn]
  refine ⟨σ, fun i => ?_, hf, fun τ hτ => hopt τ hτ⟩
  rw [hm, hsol]; simp

end MixedEFM.PolyAlg


-- ===== Forced =====

namespace MixedEFM.PolyAlg

open Finset

def forcedEnt (k : ℕ) (w : ℕ → ℕ → ℚ) (q a : ℕ) (r c : ℕ) : Option ℚ × ℕ :=
  if r < k then (if r = q ∧ c ≠ a then (none, 0) else (some (w c r), 0)) else (some 0, 0)

theorem forced_GV (N k : ℕ) (hk : k ≤ N) (w : ℕ → ℕ → ℚ) (q a : ℕ) (τ : Equiv.Perm (Fin N))
    (hf : Feas (forcedEnt k w q a) τ) :
    GV (forcedEnt k w q a) τ = ∑ r : Fin k, w (τ ⟨r, by omega⟩) r := by
  have hN : k + (N - k) = N := by omega
  unfold GV
  rw [← Fin.sum_congr' _ hN, Fin.sum_univ_add]
  simp only [Fin.cast, Fin.val_castAdd, Fin.val_natAdd]
  rw [Finset.sum_eq_zero (s := univ) (f := fun j : Fin (N - k) => _) ?z, add_zero]
  · refine Finset.sum_congr rfl fun r _ => ?_
    have h := hf ⟨r, by omega⟩
    simp only [forcedEnt, r.2, if_true] at h ⊢
    split
    · next hh => rw [if_pos hh] at h; simp at h
    · rfl
  · intro j _; simp [forcedEnt]

theorem forced_gen {solve : Solver} (hS : SolveSpec solve) (N k : ℕ) (hk : k ≤ N) (w : ℕ → ℕ → ℚ)
    (q : Fin k) (a : Fin N) :
    ∃ F : Fin k → Fin N, Function.Injective F ∧ F q = a ∧
      (∀ r : Fin k, (solve (gmat N (forcedEnt k w q a))).getD r 0 = F r) ∧
      ∀ G : Fin k → Fin N, Function.Injective G → G q = a →
        ∑ r : Fin k, w (G r) r ≤ ∑ r : Fin k, w (F r) r :=
  forced_assignment solve hS N k hk w q a

end MixedEFM.PolyAlg


-- ===== Pack =====

open MixedEFM MixedEFM.Alg Finset

namespace MixedEFM.PolyAlg

/-- pack gadget: agents (rows `< n`) choose a block slot (`< B`) or an empty column. -/
def packEnt (V : Mat) (lab bl : List ℕ) (r c : ℕ) : Option ℚ × ℕ :=
  if r < nA V then
    (if c < bl.length then (some (uL V lab r (bl.getD c 0)), cL V lab (bl.getD c 0)) else (some 0, 0))
  else (some 0, 0)

def packN (V : Mat) (bl : List ℕ) : ℕ := nA V + bl.length

def packSol (solve : Solver) (V : Mat) (lab bl : List ℕ) : List ℕ :=
  solve (gmat (packN V bl) (packEnt V lab bl))

section
variable {n m : ℕ} (v : Fin n → Fin m → ℚ)

def qU (a : Fin n) (S : Finset (Fin m)) : ℚ := ∑ g ∈ S, v a g

theorem util_qU (a : Fin n) (S : Finset (Fin m)) : (Mo v).utility a S = (qU v a S : ℝ) := by
  simp [Model.utility, Mo, qU]

def PB (lab bl : List ℕ) : Finset (Finset (Fin m)) := bl.toFinset.image (blk lab)

theorem blk_disj (lab : List ℕ) (b b' : ℕ) (h : b ≠ b') : Disjoint (blk (m := m) lab b) (blk lab b') := by
  rw [Finset.disjoint_left]; intro g h1 h2
  rw [mem_blk] at h1 h2; exact h (h1.symm.trans h2)

/-- decoded pack bundle -/
def packX (lab bl : List ℕ) (s : Fin n → ℕ) (a : Fin n) : Finset (Fin m) :=
  if s a < bl.length then blk lab (bl.getD (s a) 0) else ∅

variable (hn : 0 < n)
include hn

theorem pack_val (lab bl : List ℕ) (τ : Equiv.Perm (Fin (packN (VM v) bl))) :
    GV (packEnt (VM v) lab bl) τ =
      ∑ a : Fin n, qU v a (packX lab bl (fun a => τ ⟨a, by simp [packN, nA_VM]; omega⟩) a) ∧
    GC (packEnt (VM v) lab bl) τ =
      ∑ a : Fin n, (packX (m := m) lab bl (fun a => τ ⟨a, by simp [packN, nA_VM]; omega⟩) a).card := by
  have hN : packN (VM v) bl = n + bl.length := by simp [packN, nA_VM]
  constructor
  · unfold GV
    rw [← Fin.sum_congr' _ hN.symm, Fin.sum_univ_add]
    simp only [Fin.cast, Fin.val_castAdd, Fin.val_natAdd]
    rw [Finset.sum_eq_zero (s := univ) (f := fun j : Fin bl.length => _) ?z, add_zero]
    · refine Finset.sum_congr rfl fun a _ => ?_
      simp only [packEnt, nA_VM, a.2, if_true, packX]
      split
      · simp [uL_VM v hn, qU]
      · simp [qU]
    · intro j _; simp [packEnt, nA_VM]
  · unfold GC
    rw [← Fin.sum_congr' _ hN.symm, Fin.sum_univ_add]
    simp only [Fin.cast, Fin.val_castAdd, Fin.val_natAdd]
    rw [Finset.sum_eq_zero (s := univ) (f := fun j : Fin bl.length => _) ?z2, add_zero]
    · refine Finset.sum_congr rfl fun a _ => ?_
      simp only [packEnt, nA_VM, a.2, if_true, packX]
      split
      · rw [cL_VM v hn]
      · simp
    · intro j _; simp [packEnt, nA_VM]

omit hn in
theorem pack_allowed (lab bl : List ℕ) (hnd : bl.Nodup) (s : Fin n → ℕ) (hs : Function.Injective s) :
    Allowed (PB (m := m) lab bl) (packX lab bl s) := by
  refine ⟨fun a => ?_, fun a a' ne => ?_⟩
  · unfold packX; split
    · right; simp only [PB, Finset.mem_image, List.mem_toFinset]
      exact ⟨_, by rw [List.getD_eq_getElem _ _ (by assumption)]; exact List.getElem_mem _, rfl⟩
    · left; rfl
  · unfold packX; split
    · split
      · apply blk_disj
        rw [List.getD_eq_getElem _ _ (by assumption), List.getD_eq_getElem _ _ (by assumption)]
        intro e
        have := (List.Nodup.getElem_inj_iff hnd).mp e
        exact ne (hs this)
      · exact Finset.disjoint_empty_right _
    · exact Finset.disjoint_empty_left _

theorem pack_encode (lab bl : List ℕ) (hne : ∀ b ∈ bl, (blk (m := m) lab b).Nonempty)
    (Y : Fin n → Finset (Fin m)) (hY : Allowed (PB lab bl) Y) :
    ∃ τ : Equiv.Perm (Fin (packN (VM v) bl)),
      packX lab bl (fun a => τ ⟨a, by simp [packN, nA_VM]; omega⟩) = Y := by
  classical
  have hN : packN (VM v) bl = n + bl.length := by simp [packN, nA_VM]
  let f : Fin (packN (VM v) bl) → Option (Fin (packN (VM v) bl)) := fun i =>
    if hi : (i : ℕ) < n then
      (if h : ∃ s : Fin bl.length, Y ⟨i, hi⟩ = blk lab (bl.getD s 0) then
        some ⟨(Classical.choose h).1, by have := (Classical.choose h).2; omega⟩
      else some ⟨bl.length + i, by omega⟩)
    else none
  have key : ∀ a a' : Fin n, ∀ s : Fin bl.length, Y a = blk lab (bl.getD s 0) →
      Y a' = blk lab (bl.getD s 0) → a = a' := by
    intro a a' s h1 h2; by_contra ne; have d := hY.2 a a' ne; rw [h1, h2] at d
    have hb := hne (bl.getD s 0) (by rw [List.getD_eq_getElem _ _ s.2]; exact List.getElem_mem _)
    exact hb.ne_empty (Finset.disjoint_self_iff_empty _ |>.mp d)
  have hinj : ∀ i j k, f i = some k → f j = some k → i = j := by
    intro i j k hi hj
    dsimp only [f] at hi hj
    split_ifs at hi hj with hi' h1 hj' h2 hj' h2 <;> simp only [Option.some.injEq] at hi hj <;>
      subst hi <;> have hv := congrArg Fin.val hj <;> simp only at hv
    · have e : Classical.choose h1 = Classical.choose h2 := Fin.ext hv.symm
      have y1 := Classical.choose_spec h1
      rw [e] at y1
      have := key _ _ _ y1 (Classical.choose_spec h2)
      exact Fin.ext (by simpa using congrArg Fin.val this)
    · have := (Classical.choose h1).2; omega
    · have := (Classical.choose h2).2; omega
    · exact Fin.ext (by omega)
  obtain ⟨τ, hτ, -⟩ := extend_perm f hinj (fun _ => False) (fun _ => False) (by simp)
  refine ⟨τ, funext fun a => ?_⟩
  have ha : ((⟨a, by omega⟩ : Fin (packN (VM v) bl)) : ℕ) < n := a.2
  by_cases h : ∃ s : Fin bl.length, Y a = blk lab (bl.getD s 0)
  · have hf : f ⟨a, by omega⟩ = some ⟨(Classical.choose h).1, by have := (Classical.choose h).2; omega⟩ := by
      simp only [f]; rw [dif_pos ha, dif_pos h]
    rw [packX, hτ _ _ hf]
    simp only [(Classical.choose h).2, if_true]
    exact (Classical.choose_spec h).symm
  · have hf : f ⟨a, by omega⟩ = some ⟨bl.length + a, by omega⟩ := by
      simp only [f, ha, dif_pos]; rw [dif_neg h]
    rw [packX, hτ _ _ hf]
    simp only [show ¬ (bl.length + (a : ℕ) < bl.length) by omega, if_false]
    rcases hY.1 a with e | e
    · exact e.symm
    · exfalso
      simp only [PB, Finset.mem_image, List.mem_toFinset] at e
      obtain ⟨b, hb, e⟩ := e
      obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hb
      exact h ⟨⟨s, hs⟩, by rw [← e, List.getD_eq_getElem _ _ hs]⟩

theorem pack_best {solve : Solver} (hS : SolveSpec solve) (lab bl : List ℕ) (hnd : bl.Nodup)
    (hne : ∀ b ∈ bl, (blk (m := m) lab b).Nonempty) :
    LexBest (Mo v) (PB lab bl) (packX lab bl (fun a => (packSol solve (VM v) lab bl).getD a 0)) := by
  have hN : packN (VM v) bl = n + bl.length := by simp [packN, nA_VM]
  obtain ⟨σ, hsol, -, hopt⟩ := gadget_spec hS _ (packEnt (VM v) lab bl)
    ⟨1, fun i => by simp only [packEnt]; split_ifs <;> rfl⟩
  have hx : (fun a : Fin n => (packSol solve (VM v) lab bl).getD a 0) =
      fun a : Fin n => (σ (⟨a, by omega⟩ : Fin (packN (VM v) bl)) : ℕ) :=
    funext fun a => hsol ⟨a, by omega⟩
  rw [hx]
  have hinj : Function.Injective
      (fun a : Fin n => (σ (⟨a, by omega⟩ : Fin (packN (VM v) bl)) : ℕ)) := by
    intro a b e
    have := σ.injective (Fin.ext e)
    exact Fin.ext (by simpa using congrArg Fin.val this)
  refine ⟨pack_allowed lab bl hnd _ hinj, fun Y hY => ?_⟩
  obtain ⟨τ, hτ⟩ := pack_encode v hn lab bl hne Y hY
  have hfe : Feas (packEnt (VM v) lab bl) τ := fun i => by simp only [packEnt]; split_ifs <;> rfl
  obtain ⟨vt, ct⟩ := pack_val v hn lab bl τ
  obtain ⟨vs, cs⟩ := pack_val v hn lab bl σ
  rw [hτ] at vt ct
  simp only [util_qU]
  rw [← Rat.cast_sum, ← Rat.cast_sum]
  rcases hopt τ hfe with h | ⟨h, h'⟩
  · left; rw [vt, vs] at h; exact_mod_cast h
  · right; rw [vt, vs] at h; rw [ct, cs] at h'; exact ⟨by exact_mod_cast h, h'⟩

end

end MixedEFM.PolyAlg


-- ===== PackLoop =====

open MixedEFM MixedEFM.Alg Finset

namespace MixedEFM.PolyAlg

def remB (V : Mat) (lab bl own : List ℕ) : List ℕ :=
  bl.filter (fun b => (List.range (mI V)).all (fun g => decide (lg lab g ≠ b) || decide (lg own g = 0)))

def pickA (sol rb : List ℕ) (n b : ℕ) : ℕ :=
  (((List.range n).filter (fun a => decide (sol.getD a 0 < rb.length) &&
    decide (rb.getD (sol.getD a 0) 0 = b))).map (· + 1)).headD 0

def packRound (solve : Solver) (V : Mat) (lab bl own : List ℕ) : List ℕ :=
  (List.range (mI V)).map (fun g => if lg own g = 0 then
    pickA (packSol solve V lab (remB V lab bl own)) (remB V lab bl own) (nA V) (lg lab g) else lg own g)

def packLoop (solve : Solver) (V : Mat) (lab bl own : List ℕ) : List ℕ :=
  (packRound solve V lab bl)^[mI V] own

theorem headD_unique (n : ℕ) (p : ℕ → Bool) (a : ℕ) (ha : a < n) (hp : p a = true)
    (hu : ∀ b, b < n → p b = true → b = a) :
    (((List.range n).filter p).map (· + 1)).headD 0 = a + 1 := by
  have hmem : a ∈ (List.range n).filter p := by simp [ha, hp]
  rcases hl : (List.range n).filter p with _ | ⟨x, t⟩
  · rw [hl] at hmem; simp at hmem
  · have hx : x ∈ (List.range n).filter p := by rw [hl]; simp
    simp only [List.mem_filter, List.mem_range] at hx
    simp [hu x hx.1 hx.2]

theorem headD_none (n : ℕ) (p : ℕ → Bool) (hp : ∀ b, b < n → p b = false) :
    (((List.range n).filter p).map (· + 1)).headD 0 = 0 := by
  rw [List.filter_eq_nil_iff.mpr (fun b hb => by simp [hp b (List.mem_range.mp hb)])]; rfl

section
variable {n m : ℕ} (v : Fin n → Fin m → ℚ) (hn : 0 < n)
include hn

theorem mem_remB (lab bl own : List ℕ) (b : ℕ) :
    b ∈ remB (VM v) lab bl own ↔ b ∈ bl ∧ ∀ g : Fin m, lg lab g = b → lg own g = 0 := by
  simp only [remB, List.mem_filter, List.all_eq_true, List.mem_range, mI_VM v hn, Bool.or_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun g hg => (h2 g g.2).resolve_left (by simpa using hg)⟩
  · rintro ⟨h1, h2⟩; refine ⟨h1, fun g hg => ?_⟩
    by_cases h : lg lab g = b
    · right; exact h2 ⟨g, hg⟩ h
    · left; exact h

theorem len_packRound (solve : Solver) (lab bl own : List ℕ) :
    (packRound solve (VM v) lab bl own).length = m := by simp [packRound, mI_VM v hn]

/-- round characterization -/
theorem lg_packRound (solve : Solver) (lab bl own : List ℕ) (g : Fin m)
    (hdis : ∀ a a' : Fin n, a ≠ a' → Disjoint
      (packX (m := m) lab (remB (VM v) lab bl own) (fun a => (packSol solve (VM v) lab (remB (VM v) lab bl own)).getD a 0) a)
      (packX lab (remB (VM v) lab bl own) (fun a => (packSol solve (VM v) lab (remB (VM v) lab bl own)).getD a 0) a')) :
    let X : Fin n → Finset (Fin m) := packX lab (remB (VM v) lab bl own)
      (fun a => (packSol solve (VM v) lab (remB (VM v) lab bl own)).getD a 0)
    lg (packRound solve (VM v) lab bl own) g =
      if lg own g = 0 then (if h : ∃ a, g ∈ X a then (Classical.choose h).val + 1 else 0) else lg own g := by
  intro X
  have hg : (g : ℕ) < (List.range (mI (VM v))).length := by simp [mI_VM v hn]
  rw [packRound, lg, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by simpa using hg)]
  simp only [Option.map_some, Option.getD_some]
  split
  · rename_i h0
    have key : ∀ a : Fin n, g ∈ X a ↔
        (decide ((packSol solve (VM v) lab (remB (VM v) lab bl own)).getD a 0 < (remB (VM v) lab bl own).length) &&
         decide ((remB (VM v) lab bl own).getD ((packSol solve (VM v) lab (remB (VM v) lab bl own)).getD a 0) 0 = lg lab g)) = true := by
      intro a
      simp only [X, packX, Bool.and_eq_true, decide_eq_true_eq]
      split
      · rw [mem_blk]; constructor
        · intro h; exact ⟨by assumption, h.symm⟩
        · intro h; exact h.2.symm
      · simp only [Finset.notMem_empty, false_iff, not_and]; intro h; omega
    split
    · rename_i h
      have hc := Classical.choose_spec h
      apply headD_unique
      · rw [nA_VM]; exact (Classical.choose h).2
      · exact (key _).mp hc
      · intro b hb hp
        rw [nA_VM] at hb
        have := (key ⟨b, hb⟩).mpr hp
        by_contra ne
        have ne' : (⟨b, hb⟩ : Fin n) ≠ Classical.choose h := fun e => ne (by rw [← e])
        exact Finset.disjoint_left.mp (hdis _ _ ne') this hc
    · rename_i h
      apply headD_none
      intro b hb
      rw [nA_VM] at hb
      by_contra hp
      exact h ⟨⟨b, hb⟩, (key _).mpr (by simpa using hp)⟩
  · rfl

def Atom (lab bl own : List ℕ) : Prop :=
  ∀ b ∈ bl, ∀ g g' : Fin m, lg lab g = b → lg lab g' = b → (lg own g = 0 ↔ lg own g' = 0)

def newB (own own' : List ℕ) (a : Fin n) : Finset (Fin m) :=
  univ.filter (fun g => lg own g = 0 ∧ lg own' g = a + 1)

omit hn in
theorem filter_len_lt {α : Type} (l : List α) (p q : α → Bool) (h : ∀ a ∈ l, q a = true → p a = true)
    (b : α) (hb : b ∈ l) (hp : p b = true) (hq : q b = false) :
    (l.filter q).length < (l.filter p).length := by
  induction l with
  | nil => simp at hb
  | cons a t ih =>
    have hm := filter_len_mono t q p (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.filter_cons]
    rcases List.mem_cons.mp hb with rfl | hb'
    · simp [hp, hq]; omega
    · have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) hb'
      have ha := h a List.mem_cons_self
      by_cases hqa : q a <;> by_cases hpa : p a <;> simp_all <;> omega

omit hn in
theorem mem_PB (lab l : List ℕ) (S : Finset (Fin m)) : S ∈ PB lab l ↔ ∃ b ∈ l, blk lab b = S := by
  simp [PB]

theorem blockFamily_PB (lab l : List ℕ) (hne : ∀ b ∈ l, (blk (m := m) lab b).Nonempty)
    (hmeta : ∀ b ∈ l, ∃ i, 0 ≤ qU v i (blk lab b)) : BlockFamily (Mo v) (PB lab l) := by
  refine ⟨fun g S hS hg T hT hg' => ?_, fun S hS => ?_⟩
  · rw [mem_PB] at hS hT
    obtain ⟨b, -, rfl⟩ := hS; obtain ⟨b', -, rfl⟩ := hT
    rw [mem_blk] at hg hg'; rw [← hg, ← hg']
  · rw [mem_PB] at hS
    obtain ⟨b, hb, rfl⟩ := hS
    obtain ⟨i, hi⟩ := hmeta b hb
    exact ⟨hne b hb, i, by rw [util_qU]; exact_mod_cast hi⟩

theorem round_nil (solve : Solver) (lab bl own : List ℕ) (hl : own.length = m)
    (h : remB (VM v) lab bl own = []) : packRound solve (VM v) lab bl own = own := by
  apply List.ext_getElem (by rw [len_packRound v hn, hl])
  intro g h1 h2
  have hg : g < m := by rwa [len_packRound v hn] at h1
  have e := lg_packRound v hn solve lab bl own ⟨g, hg⟩ (fun a a' _ => by simp [packX, h])
  have e2 : ∀ a : Fin n, (⟨g, hg⟩ : Fin m) ∉ packX lab (remB (VM v) lab bl own)
      (fun a => (packSol solve (VM v) lab (remB (VM v) lab bl own)).getD a 0) a := by
    intro a; simp [packX, h]
  simp only [lg, List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at e
  rw [e]
  split
  · rename_i h0
    rw [dif_neg (by push Not; exact e2)]
    exact h0.symm
  · rfl

theorem packLoop_spec {solve : Solver} (hS : SolveSpec solve) (lab bl : List ℕ) (hnd : bl.Nodup)
    (hne : ∀ b ∈ bl, (blk (m := m) lab b).Nonempty) (hmeta : ∀ b ∈ bl, ∃ i, 0 ≤ qU v i (blk lab b)) :
    ∀ k (own : List ℕ), own.length = m → Atom (m := m) lab bl own → (remB (VM v) lab bl own).length ≤ k →
      let own' := (packRound solve (VM v) lab bl)^[k] own
      own'.length = m ∧ Atom (m := m) lab bl own' ∧ (∀ g : Fin m, lg own g ≠ 0 → lg own' g = lg own g) ∧
        (∀ g : Fin m, lg own g = 0 → lg lab g ∉ remB (VM v) lab bl own → lg own' g = 0) ∧
        PositivePack (Mo v) (PB lab (remB (VM v) lab bl own)) (newB own own') := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have emp : ∀ own : List ℕ, newB (n := n) (m := m) own own = fun _ => ∅ := by
    intro own; funext a; ext g; simp only [newB, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false, not_and]; intro h; omega
  intro k
  induction k with
  | zero =>
    intro own hl ha hk
    have h0 : remB (VM v) lab bl own = [] := List.length_eq_zero_iff.mp (by omega)
    refine ⟨hl, ha, fun _ _ => rfl, fun g h _ => h, ?_⟩
    show PositivePack (Mo v) _ (newB own own)
    rw [h0, emp]; exact packEmpty (Mo v) _ (by simp [PB])
  | succ k ih =>
    intro own hl ha hk
    by_cases h0 : remB (VM v) lab bl own = []
    · have hf := round_nil v hn solve lab bl own hl h0
      show _ ∧ _
      rw [Function.iterate_fixed hf]
      refine ⟨hl, ha, fun _ _ => rfl, fun g h _ => h, ?_⟩
      rw [h0, emp]; exact packEmpty (Mo v) _ (by simp [PB])
    set rb := remB (VM v) lab bl own with hrb
    set sol := packSol solve (VM v) lab rb
    set X : Fin n → Finset (Fin m) := packX lab rb (fun a => sol.getD a 0) with hX
    have hndr : rb.Nodup := hnd.filter _
    have hrsub : ∀ b ∈ rb, b ∈ bl := fun b hb => ((mem_remB v hn lab bl own b).mp hb).1
    have hner : ∀ b ∈ rb, (blk (m := m) lab b).Nonempty := fun b hb => hne b (hrsub b hb)
    have hbest := pack_best v hn hS lab rb hndr hner
    have hfam := blockFamily_PB v hn lab rb hner (fun b hb => hmeta b (hrsub b hb))
    have hPne : (PB (m := m) lab rb).Nonempty := by
      obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ h0
      exact ⟨_, (mem_PB lab rb _).mpr ⟨b, hb, rfl⟩⟩
    obtain ⟨he, ⟨i0, hi0⟩, hnn, hbt⟩ := pickGoodsOf (Mo v) _ hPne hfam X hbest
    have hdis := hbest.1.2
    set own1 := packRound solve (VM v) lab bl own with hown1
    have hl1 : own1.length = m := len_packRound v hn solve lab bl own
    have hr := lg_packRound v hn solve lab bl own
    -- membership in X
    have memX : ∀ (a : Fin n) (g : Fin m), g ∈ X a ↔ sol.getD a 0 < rb.length ∧ lg lab g = rb.getD (sol.getD a 0) 0 := by
      intro a g; simp only [hX, packX]; split
      · rw [mem_blk]; simp_all
      · simp_all
    have memX0 : ∀ (a : Fin n) (g : Fin m), g ∈ X a → lg own g = 0 := by
      intro a g hg
      obtain ⟨h1, h2⟩ := (memX a g).mp hg
      have : rb.getD (sol.getD a 0) 0 ∈ rb := by rw [List.getD_eq_getElem _ _ h1]; exact List.getElem_mem _
      exact ((mem_remB v hn lab bl own _).mp this).2 g h2
    have r1 : ∀ g : Fin m, lg own g ≠ 0 → lg own1 g = lg own g := by
      intro g h; rw [hr g (fun a a' ne => hdis a a' ne), if_neg h]
    have r2 : ∀ (g : Fin m) (a : Fin n), g ∈ X a → lg own1 g = a + 1 := by
      intro g a hg
      rw [hr g (fun a a' ne => hdis a a' ne), if_pos (memX0 a g hg), dif_pos ⟨a, hg⟩]
      have hc := Classical.choose_spec (⟨a, hg⟩ : ∃ a, g ∈ X a)
      by_contra ne
      have ne' : Classical.choose (⟨a, hg⟩ : ∃ a, g ∈ X a) ≠ a := fun e => ne (by rw [e])
      exact Finset.disjoint_left.mp (hdis _ _ ne') hc hg
    have r3 : ∀ g : Fin m, lg own g = 0 → (∀ a, g ∉ X a) → lg own1 g = 0 := by
      intro g h h'
      rw [hr g (fun a a' ne => hdis a a' ne), if_pos h, dif_neg (by push Not; exact h')]
    -- labels chosen
    have chosen_iff : ∀ b ∈ rb, (∃ a : Fin n, X a = blk lab b) ↔ ∃ a : Fin n, ∃ g : Fin m, lg lab g = b ∧ g ∈ X a := by
      intro b hb; constructor
      · rintro ⟨a, ha⟩
        obtain ⟨g, hg⟩ := hner b hb
        exact ⟨a, g, (mem_blk _ _ _).mp hg, by rw [ha]; exact hg⟩
      · rintro ⟨a, g, hg, hgx⟩
        refine ⟨a, ?_⟩
        obtain ⟨h1, h2⟩ := (memX a g).mp hgx
        simp only [hX, packX, if_pos h1]; rw [← h2, hg]
    have ha1 : Atom (m := m) lab bl own1 := by
      intro b hb g g' hg hg'
      by_cases hbr : b ∈ rb
      · have z := (mem_remB v hn lab bl own b).mp hbr
        have zg := z.2 g hg; have zg' := z.2 g' hg'
        have same : ∀ a, g ∈ X a ↔ g' ∈ X a := fun a => by rw [memX, memX, hg, hg']
        by_cases hx : ∃ a, g ∈ X a
        · obtain ⟨a, hx⟩ := hx
          rw [r2 g a hx, r2 g' a ((same a).mp hx)]
        · push Not at hx
          rw [r3 g zg hx, r3 g' zg' (fun a h => hx a ((same a).mpr h))]
      · have : ¬ ∀ g : Fin m, lg lab g = b → lg own g = 0 := fun h =>
          hbr ((mem_remB v hn lab bl own b).mpr ⟨hb, h⟩)
        push Not at this
        obtain ⟨g0, hg0, hne0⟩ := this
        have n1 : lg own g ≠ 0 := fun e => hne0 ((ha b hb g0 g hg0 hg).mpr e)
        have n2 : lg own g' ≠ 0 := fun e => hne0 ((ha b hb g0 g' hg0 hg').mpr e)
        rw [r1 g n1, r1 g' n2]; simp [n1, n2]
    -- remaining labels after the round
    have rem1 : ∀ b, b ∈ remB (VM v) lab bl own1 ↔ b ∈ rb ∧ ¬ ∃ a : Fin n, X a = blk lab b := by
      intro b
      rw [mem_remB v hn, mem_remB v hn]
      constructor
      · rintro ⟨hb, h⟩
        have hbr : b ∈ rb := by
          rw [hrb, mem_remB v hn]; refine ⟨hb, fun g hg => ?_⟩
          by_contra hne'; have := r1 g hne'; rw [h g hg] at this; exact hne' this.symm
        refine ⟨(mem_remB v hn lab bl own b).mp hbr, ?_⟩
        rw [chosen_iff b hbr]; rintro ⟨a, g, hg, hgx⟩
        have := r2 g a hgx; rw [h g hg] at this; omega
      · rintro ⟨⟨hb, h⟩, hc⟩
        refine ⟨hb, fun g hg => ?_⟩
        have hbr : b ∈ rb := (mem_remB v hn lab bl own b).mpr ⟨hb, h⟩
        rw [chosen_iff b hbr] at hc; push Not at hc
        exact r3 g (h g hg) (fun a hx => hc a g hg hx)
    have hPB1 : PB lab (remB (VM v) lab bl own1) = (PB lab rb).filter (fun S => ∀ j, S ≠ X j) := by
      ext S
      simp only [Finset.mem_filter, mem_PB]
      constructor
      · rintro ⟨b, hb, rfl⟩
        obtain ⟨hbr, hc⟩ := (rem1 b).mp hb
        exact ⟨⟨b, hbr, rfl⟩, fun j e => hc ⟨j, e.symm⟩⟩
      · rintro ⟨⟨b, hbr, rfl⟩, hj⟩
        exact ⟨b, (rem1 b).mpr ⟨hbr, fun ⟨a, e⟩ => hj a e.symm⟩, rfl⟩
    have hlt : (remB (VM v) lab bl own1).length < rb.length := by
      obtain ⟨b0, hb0, he0⟩ := (mem_PB lab rb _).mp hi0
      have hbl0 := hrsub b0 hb0
      simp only [remB] at hb0 ⊢
      apply filter_len_lt bl
      · intro b hbl hq
        have := (rem1 b).mp ((List.mem_filter.mpr ⟨hbl, hq⟩))
        exact (List.mem_filter.mp this.1).2
      · exact hbl0
      · exact (List.mem_filter.mp hb0).2
      · by_contra hq; simp only [Bool.not_eq_false] at hq
        exact ((rem1 b0).mp (List.mem_filter.mpr ⟨hbl0, hq⟩)).2 ⟨i0, he0.symm⟩
    obtain ⟨hl', ha', hk1, hk2, hpp⟩ := ih own1 hl1 ha1 (by omega)
    rw [Function.iterate_succ_apply]
    refine ⟨hl', ha', fun g h => by rw [hk1 g (by rw [r1 g h]; exact h), r1 g h], fun g h hg => ?_, ?_⟩
    · have hx : ∀ a, g ∉ X a := fun a hx => hg (by
        obtain ⟨h1, h2⟩ := (memX a g).mp hx
        rw [h2, List.getD_eq_getElem _ _ h1]; exact List.getElem_mem _)
      have z := r3 g h hx
      exact hk2 g z (fun hm => hg ((rem1 _).mp hm).1)
    · rw [hPB1] at hpp
      have key : newB own ((packRound solve (VM v) lab bl)^[k] own1) =
          fun a => X a ∪ newB own1 ((packRound solve (VM v) lab bl)^[k] own1) a := by
        funext a; ext g
        simp only [newB, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨h0', h1'⟩
          by_cases hx : ∃ a', g ∈ X a'
          · obtain ⟨a', hx⟩ := hx
            have e1 := r2 g a' hx
            rw [hk1 g (by rw [e1]; omega), e1] at h1'
            have : a = a' := Fin.ext (by omega)
            subst this; left; exact hx
          · push Not at hx
            right; exact ⟨r3 g h0' hx, h1'⟩
        · rintro (hx | ⟨hz, hy⟩)
          · have e1 := r2 g a hx
            exact ⟨memX0 a g hx, by rw [hk1 g (by rw [e1]; omega), e1]⟩
          · refine ⟨?_, hy⟩
            by_contra hne'; rw [r1 g hne'] at hz; exact hne' hz
      rw [key]
      exact packStep (Mo v) _ hfam X hbest.1.1 hdis he hnn hbt _ (by convert hpp)

end

end MixedEFM.PolyAlg


-- ===== Rows =====

open MixedEFM MixedEFM.Alg Finset

namespace MixedEFM.PolyAlg

def zsL (V : Mat) (lab : List ℕ) : List ℕ := (List.range (mI V)).filter (fun g => lg lab g = 0)

def rC (V : Mat) (lab : List ℕ) : ℕ := (zsL V lab).length
def rQ (V : Mat) (lab : List ℕ) : ℕ := rowQ (nA V) (rC V lab)

def rowEnt (V : Mat) (lab : List ℕ) (r c : ℕ) : Option ℚ × ℕ :=
  if r < rC V lab then
    (if c < nA V then (some (val V c ((zsL V lab).getD r 0)), 1)
     else if nA V + mI V + rQ V lab ≤ c then (some 0, 0) else (none, 0))
  else if r < rC V lab + nA V then
    (if c = r - rC V lab then (some 0, 0)
     else if nA V ≤ c ∧ c < nA V + mI V then
       (if 0 < cL V lab (c - nA V + 1) ∧ 0 ≤ uL V lab (r - rC V lab) (c - nA V + 1) then
          (some (uL V lab (r - rC V lab) (c - nA V + 1)), cL V lab (c - nA V + 1))
        else (none, 0))
     else if nA V + mI V ≤ c ∧ c < nA V + mI V + rQ V lab then (some 0, 0)
     else (none, 0))
  else (if nA V ≤ c ∧ c < nA V + mI V + rQ V lab then (some 0, 0) else (none, 0))

def rowN (V : Mat) (lab : List ℕ) : ℕ := rC V lab + nA V + mI V

def rowSol (solve : Solver) (V : Mat) (lab : List ℕ) : List ℕ :=
  solve (gmat (rowN V lab) (rowEnt V lab))

theorem rowQ_le (n z : ℕ) : rowQ n z ≤ z := by
  unfold rowQ; split
  · exact le_rfl
  · split
    · omega
    · exact Nat.mod_le _ _

theorem rowQ_le_n (n z : ℕ) (h : 0 < n) : rowQ n z ≤ n := by
  unfold rowQ; split
  · assumption
  · split
    · exact le_rfl
    · exact (Nat.mod_lt _ h).le

section
variable {n m : ℕ} (v : Fin n → Fin m → ℚ) (hn : 0 < n)

def sOf {N : ℕ} (τ : Equiv.Perm (Fin N)) (i : ℕ) : ℕ := if h : i < N then τ ⟨i, h⟩ else 0

/-- decoded row bundles from a column-choice function `s` -/
def rowX (lab : List ℕ) (zs : List ℕ) (s : ℕ → ℕ) (a : Fin n) : Finset (Fin m) :=
  (univ.filter fun g : Fin m => ∃ t < zs.length, zs.getD t 0 = g ∧ s t = a) ∪
  (if n ≤ s (zs.length + a) ∧ s (zs.length + a) < n + m then blk lab (s (zs.length + a) - n + 1) else ∅)

include hn

theorem mem_zsL (lab : List ℕ) (g : ℕ) : g ∈ zsL (VM v) lab ↔ g < m ∧ lg lab g = 0 := by
  simp [zsL, mI_VM v hn]

theorem zsL_nodup (lab : List ℕ) : (zsL (VM v) lab).Nodup := List.nodup_range.filter _

theorem zsL_get (lab : List ℕ) (t : ℕ) (ht : t < rC (VM v) lab) :
    (zsL (VM v) lab).getD t 0 < m ∧ lg lab ((zsL (VM v) lab).getD t 0) = 0 := by
  rw [List.getD_eq_getElem _ _ ht]
  exact (mem_zsL v hn lab _).mp (List.getElem_mem _)

theorem zsL_inj (lab : List ℕ) (t t' : ℕ) (ht : t < rC (VM v) lab) (ht' : t' < rC (VM v) lab)
    (e : (zsL (VM v) lab).getD t 0 = (zsL (VM v) lab).getD t' 0) : t = t' := by
  rw [List.getD_eq_getElem _ _ ht, List.getD_eq_getElem _ _ ht'] at e
  exact (List.Nodup.getElem_inj_iff (zsL_nodup v hn lab)).mp e

theorem zsL_len (lab : List ℕ) : rC (VM v) lab = (Zs (m := m) lab).card := by
  rw [rC, zsL, mI_VM v hn, len_filter_fin]; simp [Zs, blk]

theorem zsL_surj (lab : List ℕ) (g : Fin m) (hg : lg lab g = 0) :
    ∃ t < rC (VM v) lab, (zsL (VM v) lab).getD t 0 = g := by
  obtain ⟨t, ht, e⟩ := List.getElem_of_mem ((mem_zsL v hn lab g).mpr ⟨g.2, hg⟩)
  exact ⟨t, ht, by rw [List.getD_eq_getElem _ _ ht, e]⟩

omit hn in
theorem sOf_lt {N : ℕ} (τ : Equiv.Perm (Fin N)) (i : ℕ) (h : i < N) : sOf τ i < N := by
  simp [sOf, h]

theorem rowN_eq (lab : List ℕ) : rowN (VM v) lab = rC (VM v) lab + n + m := by
  simp [rowN, nA_VM, mI_VM v hn]

theorem rQ_eq (lab : List ℕ) : rQ (VM v) lab = rowQ n (rC (VM v) lab) := by simp [rQ, nA_VM]

/-- feasibility facts -/
theorem row_feas (lab : List ℕ) (τ : Equiv.Perm (Fin (rowN (VM v) lab)))
    (hf : Feas (rowEnt (VM v) lab) τ) :
    (∀ t < rC (VM v) lab, sOf τ t < n ∨ n + m + rQ (VM v) lab ≤ sOf τ t) ∧
    (∀ a < n, sOf τ (rC (VM v) lab + a) = a ∨
      (n ≤ sOf τ (rC (VM v) lab + a) ∧ sOf τ (rC (VM v) lab + a) < n + m ∧
        0 < cL (VM v) lab (sOf τ (rC (VM v) lab + a) - n + 1) ∧
        0 ≤ uL (VM v) lab a (sOf τ (rC (VM v) lab + a) - n + 1)) ∨
      (n + m ≤ sOf τ (rC (VM v) lab + a) ∧ sOf τ (rC (VM v) lab + a) < n + m + rQ (VM v) lab)) ∧
    (∀ r, rC (VM v) lab + n ≤ r → r < rC (VM v) lab + n + m →
      n ≤ sOf τ r ∧ sOf τ r < n + m + rQ (VM v) lab) ∧
    (∀ r < rC (VM v) lab + n + m, sOf τ r < n → r < rC (VM v) lab ∨ r = rC (VM v) lab + sOf τ r) ∧
    (∀ r < rC (VM v) lab + n + m, n + m + rQ (VM v) lab ≤ sOf τ r → r < rC (VM v) lab) := by
  have hN := rowN_eq v hn lab
  have key : ∀ r (hr : r < rC (VM v) lab + n + m), (rowEnt (VM v) lab r (sOf τ r)).1.isSome := by
    intro r hr
    have := hf ⟨r, by omega⟩
    simpa [sOf, show r < rowN (VM v) lab by omega] using this
  have hsl : ∀ r < rC (VM v) lab + n + m, sOf τ r < rC (VM v) lab + n + m := fun r hr => by
    have := sOf_lt τ r (by omega); omega
  refine ⟨fun t ht => ?_, fun a ha => ?_, fun r h1 h2 => ?_, fun r hr hs => ?_, fun r hr hs => ?_⟩
  · have := key t (by omega)
    simp only [rowEnt, nA_VM, mI_VM v hn] at this
    rw [if_pos ht] at this
    split_ifs at this with h1 h2 <;> simp_all
  · have := key (rC (VM v) lab + a) (by omega)
    simp only [rowEnt, nA_VM, mI_VM v hn] at this
    rw [if_neg (by omega), if_pos (by omega)] at this
    simp only [show rC (VM v) lab + a - rC (VM v) lab = a by omega] at this
    split_ifs at this with h1 h2 h3 h4 <;> simp_all
  · have := key r (by omega)
    simp only [rowEnt, nA_VM, mI_VM v hn] at this
    rw [if_neg (by omega), if_neg (by omega)] at this
    split_ifs at this with h1 <;> simp_all
  · have := key r hr
    simp only [rowEnt, nA_VM, mI_VM v hn] at this
    by_cases h1 : r < rC (VM v) lab
    · exact Or.inl h1
    rw [if_neg h1] at this
    right
    split_ifs at this with h2 h3 h4 h5 h6 <;> simp_all <;> omega
  · have k := key r hr
    have hl := hsl r hr
    simp only [rowEnt, nA_VM, mI_VM v hn] at k
    by_contra h1
    rw [if_neg h1] at k
    split_ifs at k with h2 h3 h4 h5 h6 <;> (try simp at k) <;> omega

def Ch (lab : List ℕ) (s : ℕ → ℕ) (a : Fin n) : Finset (Fin m) :=
  univ.filter fun g : Fin m => ∃ t < rC (VM v) lab, (zsL (VM v) lab).getD t 0 = g ∧ s t = a

def Bl (lab : List ℕ) (s : ℕ → ℕ) (a : Fin n) : Finset (Fin m) :=
  if n ≤ s (rC (VM v) lab + a) ∧ s (rC (VM v) lab + a) < n + m then
    blk lab (s (rC (VM v) lab + a) - n + 1) else ∅

omit hn in
theorem rowX_eq (lab : List ℕ) (s : ℕ → ℕ) (a : Fin n) :
    rowX lab (zsL (VM v) lab) s a = Ch v lab s a ∪ Bl v lab s a := rfl

theorem ch_sum (lab : List ℕ) (s : ℕ → ℕ) {β : Type} [AddCommMonoid β] (F : ℕ → ℕ → β) :
    ∑ a : Fin n, ∑ g ∈ Ch v lab s a, F a g =
      ∑ t ∈ Finset.range (rC (VM v) lab), (if s t < n then F (s t) ((zsL (VM v) lab).getD t 0) else 0) := by
  have h1 : ∀ a : Fin n, ∑ g ∈ Ch v lab s a, F a g =
      ∑ t ∈ (Finset.range (rC (VM v) lab)).filter (fun t => s t = a), F a ((zsL (VM v) lab).getD t 0) := by
    intro a
    symm
    apply Finset.sum_bij (fun t ht => (⟨(zsL (VM v) lab).getD t 0,
      (zsL_get v hn lab t (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)).1⟩ : Fin m))
    · intro t ht
      simp only [Ch, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at ht ⊢
      exact ⟨t, ht.1, rfl, ht.2⟩
    · intro t ht t' ht' e
      simp only [Finset.mem_filter, Finset.mem_range] at ht ht'
      exact zsL_inj v hn lab t t' ht.1 ht'.1 (by simpa using congrArg Fin.val e)
    · intro g hg
      simp only [Ch, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      obtain ⟨t, ht, e, hs⟩ := hg
      exact ⟨t, by simp [ht, hs], Fin.ext e⟩
    · intro t ht; rfl
  simp_rw [h1, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  split
  · rename_i h
    rw [Finset.sum_eq_single (⟨s t, h⟩ : Fin n)]
    · simp
    · intro b _ hb; rw [if_neg]; intro e; exact hb (Fin.ext e.symm)
    · simp
  · rename_i h
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [if_neg]; intro e; exact h (e ▸ a.2)

omit hn in
theorem sOf_inj {N : ℕ} (τ : Equiv.Perm (Fin N)) (t t' : ℕ) (h : t < N) (h' : t' < N)
    (e : sOf τ t = sOf τ t') : t = t' := by
  simp only [sOf, h, h', dif_pos] at e
  have := τ.injective (Fin.ext e)
  simpa using congrArg Fin.val this

omit hn in
theorem sOf_surj {N : ℕ} (τ : Equiv.Perm (Fin N)) (c : ℕ) (hc : c < N) : ∃ r < N, sOf τ r = c :=
  ⟨τ.symm ⟨c, hc⟩, (τ.symm ⟨c, hc⟩).2, by simp [sOf]⟩

theorem row_structure (lab : List ℕ) (τ : Equiv.Perm (Fin (rowN (VM v) lab)))
    (hf : Feas (rowEnt (VM v) lab) τ) (a : Fin n) :
    (Ch v lab (sOf τ) a = ∅ ∧ Bl v lab (sOf τ) a = ∅ ∧ ¬ ∃ t < rC (VM v) lab, sOf τ t = a) ∨
    (∃ t, ∃ ht : t < rC (VM v) lab, sOf τ t = a ∧
      Ch v lab (sOf τ) a = {⟨(zsL (VM v) lab).getD t 0, (zsL_get v hn lab t ht).1⟩}) := by
  have hN := rowN_eq v hn lab
  obtain ⟨f1, f2, f3, f4, f5⟩ := row_feas v hn lab τ hf
  by_cases hex : ∃ t < rC (VM v) lab, sOf τ t = a
  · obtain ⟨t, ht, hs⟩ := hex
    right; refine ⟨t, ht, hs, ?_⟩
    ext g; simp only [Ch, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨t', ht', e, hs'⟩
      have := sOf_inj τ t t' (by omega) (by omega) (by rw [hs, hs'])
      subst this; exact Fin.ext e.symm
    · rintro rfl; exact ⟨t, ht, rfl, hs⟩
  · left
    refine ⟨?_, ?_, hex⟩
    · ext g; simp only [Ch, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨t, ht, -, hs⟩; exact hex ⟨t, ht, hs⟩
    · obtain ⟨r, hr, hs⟩ := sOf_surj τ a (by omega)
      rcases f4 r (by omega) (by omega) with h | h
      · exact absurd ⟨r, h, hs⟩ hex
      · rw [hs] at h; subst h
        simp only [Bl, hs]; rw [if_neg (by omega)]

theorem row_decode_row (lab : List ℕ) (τ : Equiv.Perm (Fin (rowN (VM v) lab)))
    (hf : Feas (rowEnt (VM v) lab) τ) :
    Row (Agent := Fin n) (Zs (m := m) lab) (Ps lab) (rowQ n (rC (VM v) lab))
      (rowX lab (zsL (VM v) lab) (sOf τ)) := by
  have hN := rowN_eq v hn lab
  obtain ⟨f1, f2, f3, f4, f5⟩ := row_feas v hn lab τ hf
  have hq := rowQ_le n (rC (VM v) lab)
  rw [rQ_eq v hn] at f1 f2 f3 f5
  -- block part is a legal block
  have hbl : ∀ a : Fin n, Bl v lab (sOf τ) a = ∅ ∨
      ∃ b, (1 ≤ b ∧ b ≤ m) ∧ (blk (m := m) lab b).Nonempty ∧ Bl v lab (sOf τ) a = blk lab b := by
    intro a
    unfold Bl
    split
    · rename_i h
      right
      refine ⟨_, ⟨by omega, by omega⟩, ?_, rfl⟩
      rcases f2 a a.2 with e | ⟨-, -, hc, -⟩ | ⟨e1, -⟩
      · omega
      · rw [cL_VM v hn] at hc; exact Finset.card_pos.mp hc
      · omega
    · left; rfl
  refine ⟨fun a => ?_, fun a a' ne => ?_, ?_⟩
  · rw [rowX_eq]
    rcases row_structure v hn lab τ hf a with ⟨h1, h2, -⟩ | ⟨t, ht, hs, h1⟩
    · left; rw [h1, h2, Finset.union_empty]
    · right
      have hz := zsL_get v hn lab t ht
      refine ⟨⟨_, hz.1⟩, by simp only [Zs, blk, Finset.mem_filter, Finset.mem_univ, true_and]; exact hz.2, ?_⟩
      rcases hbl a with h2 | ⟨b, hb, hne, h2⟩
      · exact ⟨∅, Finset.empty_subset _, by rw [h1, h2, Finset.biUnion_empty, Finset.union_empty]; rfl⟩
      · refine ⟨{blk lab b}, ?_, by rw [h1, h2, Finset.singleton_biUnion, Finset.insert_eq]; rfl⟩
        rw [Finset.singleton_subset_iff, mem_Ps]; exact ⟨b, hb, hne, rfl⟩
  · rw [rowX_eq, rowX_eq]
    have chch : Disjoint (Ch v lab (sOf τ) a) (Ch v lab (sOf τ) a') := by
      rw [Finset.disjoint_left]
      intro g h1 h2
      simp only [Ch, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      obtain ⟨t, ht, e, hs⟩ := h1; obtain ⟨t', ht', e', hs'⟩ := h2
      have := zsL_inj v hn lab t t' ht ht' (by rw [e, e'])
      subst this; exact ne (Fin.ext (by rw [← hs, ← hs']))
    have chbl : ∀ x y : Fin n, Disjoint (Ch v lab (sOf τ) x) (Bl v lab (sOf τ) y) := by
      intro x y
      rw [Finset.disjoint_left]
      intro g h1 h2
      simp only [Ch, Finset.mem_filter, Finset.mem_univ, true_and] at h1
      obtain ⟨t, ht, e, -⟩ := h1
      have hz := (zsL_get v hn lab t ht).2
      rw [e] at hz
      unfold Bl at h2; split at h2
      · rw [mem_blk] at h2; omega
      · simp at h2
    have blbl : Disjoint (Bl v lab (sOf τ) a) (Bl v lab (sOf τ) a') := by
      unfold Bl
      split
      · split
        · apply blk_disj
          have hne : sOf τ (rC (VM v) lab + a) ≠ sOf τ (rC (VM v) lab + a') := fun e => ne (Fin.ext (by
            have := sOf_inj τ (rC (VM v) lab + a) (rC (VM v) lab + a') (by omega) (by omega) e; omega))
          omega
        · exact Finset.disjoint_empty_right _
      · exact Finset.disjoint_empty_left _
    exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨chch, chbl a a'⟩,
      Finset.disjoint_union_right.mpr ⟨(chbl a' a).symm, blbl⟩⟩
  · -- count
    have hA : (univ.filter fun a : Fin n => rowX (m := m) lab (zsL (VM v) lab) (sOf τ) a ≠ ∅) =
        univ.filter fun a : Fin n => ∃ t < rC (VM v) lab, sOf τ t = a := by
      refine Finset.filter_congr (fun a _ => ?_)
      rw [rowX_eq]
      rcases row_structure v hn lab τ hf a with ⟨h1, h2, h3⟩ | ⟨t, ht, hs, h1⟩
      · rw [h1, h2]; simp only [Finset.union_empty, ne_eq, not_true_eq_false, false_iff]; exact h3
      · rw [h1]
        exact ⟨fun _ => ⟨t, ht, hs⟩, fun _ => by simp⟩
    rw [hA]
    let T1 := (Finset.range (rC (VM v) lab)).filter fun t => sOf τ t < n
    let T2 := (Finset.range (rC (VM v) lab)).filter fun t => n + m + rowQ n (rC (VM v) lab) ≤ sOf τ t
    have e1 : (univ.filter fun a : Fin n => ∃ t < rC (VM v) lab, sOf τ t = a).card = T1.card := by
      symm
      apply Finset.card_bij (fun t ht => (⟨sOf τ t, (Finset.mem_filter.mp ht).2⟩ : Fin n))
      · intro t ht
        simp only [T1, Finset.mem_filter, Finset.mem_range] at ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨t, ht.1, rfl⟩
      · intro t ht t' ht' e
        simp only [T1, Finset.mem_filter, Finset.mem_range] at ht ht'
        exact sOf_inj τ t t' (by omega) (by omega) (by simpa using congrArg Fin.val e)
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        obtain ⟨t, ht, hs⟩ := ha
        exact ⟨t, by simp [T1, ht, hs], Fin.ext hs⟩
    have e2 : T1.card + T2.card = rC (VM v) lab := by
      rw [← Finset.card_union_of_disjoint]
      · have : T1 ∪ T2 = Finset.range (rC (VM v) lab) := by
          ext t; simp only [T1, T2, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro (h | h) <;> exact h.1
          · intro h; rcases f1 t h with h' | h'
            · exact Or.inl ⟨h, h'⟩
            · exact Or.inr ⟨h, h'⟩
        rw [this, Finset.card_range]
      · rw [Finset.disjoint_left]; intro t h1 h2
        simp only [T1, T2, Finset.mem_filter] at h1 h2; omega
    have e3 : T2.card = rC (VM v) lab - rowQ n (rC (VM v) lab) := by
      have : T2.card = (Finset.Ico (n + m + rowQ n (rC (VM v) lab)) (rC (VM v) lab + n + m)).card := by
        apply Finset.card_bij (fun t _ => sOf τ t)
        · intro t ht
          simp only [T2, Finset.mem_filter, Finset.mem_range] at ht
          simp only [Finset.mem_Ico]
          exact ⟨ht.2, by have := sOf_lt τ t (by omega); omega⟩
        · intro t ht t' ht' e
          simp only [T2, Finset.mem_filter, Finset.mem_range] at ht ht'
          exact sOf_inj τ t t' (by omega) (by omega) e
        · intro c hc
          simp only [Finset.mem_Ico] at hc
          obtain ⟨r, hr, hs⟩ := sOf_surj τ c (by omega)
          refine ⟨r, ?_, hs⟩
          have := f5 r (by omega) (by omega)
          simp only [T2, Finset.mem_filter, Finset.mem_range]; omega
      rw [this, Nat.card_Ico]; omega
    rw [e1]; omega

theorem ch_bl_disj (lab : List ℕ) (s : ℕ → ℕ) (x y : Fin n) :
    Disjoint (Ch v lab s x) (Bl v lab s y) := by
  rw [Finset.disjoint_left]
  intro g h1 h2
  simp only [Ch, Finset.mem_filter, Finset.mem_univ, true_and] at h1
  obtain ⟨t, ht, e, -⟩ := h1
  have hz := (zsL_get v hn lab t ht).2
  rw [e] at hz
  unfold Bl at h2; split at h2
  · rw [mem_blk] at h2; omega
  · simp at h2

theorem row_val (lab : List ℕ) (τ : Equiv.Perm (Fin (rowN (VM v) lab)))
    (hf : Feas (rowEnt (VM v) lab) τ) :
    GV (rowEnt (VM v) lab) τ = ∑ a : Fin n, qU v a (rowX lab (zsL (VM v) lab) (sOf τ) a) ∧
    GC (rowEnt (VM v) lab) τ = ∑ a : Fin n, (rowX (m := m) lab (zsL (VM v) lab) (sOf τ) a).card := by
  have hN := rowN_eq v hn lab
  obtain ⟨f1, f2, f3, f4, f5⟩ := row_feas v hn lab τ hf
  rw [rQ_eq v hn] at f1 f2 f3 f5
  have hsof : ∀ i : Fin (rowN (VM v) lab), (τ i : ℕ) = sOf τ i := fun i => by simp [sOf]
  -- utility split
  have hsplit : ∀ a : Fin n, rowX (m := m) lab (zsL (VM v) lab) (sOf τ) a = Ch v lab (sOf τ) a ∪ Bl v lab (sOf τ) a :=
    fun a => rfl
  -- chore rows
  have hch : ∀ t ∈ Finset.range (rC (VM v) lab), rowEnt (VM v) lab t (sOf τ t) =
      if sOf τ t < n then (some (val (VM v) (sOf τ t) ((zsL (VM v) lab).getD t 0)), 1) else
        (if n + m + rowQ n (rC (VM v) lab) ≤ sOf τ t then (some 0, 0) else (none, 0)) := by
    intro t ht
    rw [Finset.mem_range] at ht
    simp only [rowEnt, nA_VM, mI_VM v hn, rQ_eq v hn, if_pos ht]
  -- agent rows
  have hag : ∀ a ∈ Finset.range n, rowEnt (VM v) lab (rC (VM v) lab + a) (sOf τ (rC (VM v) lab + a)) =
      if n ≤ sOf τ (rC (VM v) lab + a) ∧ sOf τ (rC (VM v) lab + a) < n + m then
        (some (uL (VM v) lab a (sOf τ (rC (VM v) lab + a) - n + 1)), cL (VM v) lab (sOf τ (rC (VM v) lab + a) - n + 1))
      else (if sOf τ (rC (VM v) lab + a) = a then (some 0, 0) else
        (if n + m ≤ sOf τ (rC (VM v) lab + a) ∧ sOf τ (rC (VM v) lab + a) < n + m + rowQ n (rC (VM v) lab) then (some 0, 0) else (none, 0))) := by
    intro a ha
    rw [Finset.mem_range] at ha
    simp only [rowEnt, nA_VM, mI_VM v hn, rQ_eq v hn]
    rw [if_neg (by omega), if_pos (by omega)]
    simp only [show rC (VM v) lab + a - rC (VM v) lab = a by omega]
    have hf2 := f2 a ha
    clear f1 f2 f3 f4 f5 hch
    generalize sOf τ (rC (VM v) lab + a) = c at *
    rcases hf2 with e | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩ <;> split_ifs <;> first | rfl | omega | (exfalso; tauto)
  have hfil : ∀ j ∈ Finset.range m, rowEnt (VM v) lab (rC (VM v) lab + n + j) (sOf τ (rC (VM v) lab + n + j)) =
      if n ≤ sOf τ (rC (VM v) lab + n + j) ∧ sOf τ (rC (VM v) lab + n + j) < n + m + rowQ n (rC (VM v) lab)
      then (some 0, 0) else (none, 0) := by
    intro j hj
    simp only [rowEnt, nA_VM, mI_VM v hn, rQ_eq v hn]
    rw [if_neg (by omega), if_neg (by omega)]
  have hbl : ∀ a : Fin n, Bl v lab (sOf τ) a = if n ≤ sOf τ (rC (VM v) lab + a) ∧ sOf τ (rC (VM v) lab + a) < n + m then
      blk lab (sOf τ (rC (VM v) lab + a) - n + 1) else ∅ := fun a => rfl
  constructor
  · unfold GV
    rw [Finset.sum_congr rfl (fun i _ => by rw [hsof i]),
      Fin.sum_univ_eq_sum_range (fun k => (rowEnt (VM v) lab k (sOf τ k)).1.getD 0),
      show Finset.range (rowN (VM v) lab) = Finset.range (rC (VM v) lab + n + m) by rw [hN]]
    simp only [Finset.sum_range_add]
    have p1 : ∑ t ∈ Finset.range (rC (VM v) lab), (rowEnt (VM v) lab t (sOf τ t)).1.getD 0 =
        ∑ t ∈ Finset.range (rC (VM v) lab),
          (if sOf τ t < n then val (VM v) (sOf τ t) ((zsL (VM v) lab).getD t 0) else 0) :=
      Finset.sum_congr rfl (fun t ht => by rw [hch t ht]; split <;> [rfl; (split <;> rfl)])
    have p2 : ∑ x ∈ Finset.range n, (rowEnt (VM v) lab (rC (VM v) lab + x) (sOf τ (rC (VM v) lab + x))).1.getD 0 =
        ∑ x ∈ Finset.range n, (if n ≤ sOf τ (rC (VM v) lab + x) ∧ sOf τ (rC (VM v) lab + x) < n + m then
          uL (VM v) lab x (sOf τ (rC (VM v) lab + x) - n + 1) else 0) :=
      Finset.sum_congr rfl (fun x hx => by
        rw [hag x hx]; split <;> [rfl; (split <;> [rfl; (split <;> rfl)])])
    have p3 : ∑ x ∈ Finset.range m,
        (rowEnt (VM v) lab (rC (VM v) lab + n + x) (sOf τ (rC (VM v) lab + n + x))).1.getD 0 = 0 :=
      Finset.sum_eq_zero (fun x hx => by rw [hfil x hx]; split <;> rfl)
    rw [p1, p2, p3, add_zero]
    have e2 : ∀ a : Fin n, qU v a (rowX lab (zsL (VM v) lab) (sOf τ) a) =
        qU v a (Ch v lab (sOf τ) a) + qU v a (Bl v lab (sOf τ) a) := fun a => by
      rw [hsplit, qU, Finset.sum_union (ch_bl_disj v hn lab _ a a)]; rfl
    rw [Finset.sum_congr rfl (fun a _ => e2 a), Finset.sum_add_distrib]
    congr 1
    · have := ch_sum v hn lab (sOf τ) (fun a g => val (VM v) a g)
      simp only [qU]
      rw [show (∑ a : Fin n, ∑ g ∈ Ch v lab (sOf τ) a, v a g) =
          ∑ a : Fin n, ∑ g ∈ Ch v lab (sOf τ) a, val (VM v) a g from by simp [val_VM], this]
    · rw [← Fin.sum_univ_eq_sum_range (fun x => if n ≤ sOf τ (rC (VM v) lab + x) ∧
          sOf τ (rC (VM v) lab + x) < n + m then uL (VM v) lab x (sOf τ (rC (VM v) lab + x) - n + 1) else 0)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hbl]
      split
      · rw [qU, ← uL_VM v hn]
      · simp [qU]
  · unfold GC
    rw [Finset.sum_congr rfl (fun i _ => by rw [hsof i]),
      Fin.sum_univ_eq_sum_range (fun k => (rowEnt (VM v) lab k (sOf τ k)).2),
      show Finset.range (rowN (VM v) lab) = Finset.range (rC (VM v) lab + n + m) by rw [hN]]
    simp only [Finset.sum_range_add]
    have p1 : ∑ t ∈ Finset.range (rC (VM v) lab), (rowEnt (VM v) lab t (sOf τ t)).2 =
        ∑ t ∈ Finset.range (rC (VM v) lab), (if sOf τ t < n then 1 else 0) :=
      Finset.sum_congr rfl (fun t ht => by rw [hch t ht]; split <;> [rfl; (split <;> rfl)])
    have p2 : ∑ x ∈ Finset.range n, (rowEnt (VM v) lab (rC (VM v) lab + x) (sOf τ (rC (VM v) lab + x))).2 =
        ∑ x ∈ Finset.range n, (if n ≤ sOf τ (rC (VM v) lab + x) ∧ sOf τ (rC (VM v) lab + x) < n + m then
          cL (VM v) lab (sOf τ (rC (VM v) lab + x) - n + 1) else 0) :=
      Finset.sum_congr rfl (fun x hx => by
        rw [hag x hx]; split <;> [rfl; (split <;> [rfl; (split <;> rfl)])])
    have p3 : ∑ x ∈ Finset.range m,
        (rowEnt (VM v) lab (rC (VM v) lab + n + x) (sOf τ (rC (VM v) lab + n + x))).2 = 0 :=
      Finset.sum_eq_zero (fun x hx => by rw [hfil x hx]; split <;> rfl)
    rw [p1, p2, p3, add_zero]
    have e2 : ∀ a : Fin n, (rowX (m := m) lab (zsL (VM v) lab) (sOf τ) a).card =
        (Ch v lab (sOf τ) a).card + (Bl v lab (sOf τ) a).card := fun a => by
      rw [hsplit, Finset.card_union_of_disjoint (ch_bl_disj v hn lab _ a a)]
    rw [Finset.sum_congr rfl (fun a _ => e2 a), Finset.sum_add_distrib]
    congr 1
    · have := ch_sum v hn lab (sOf τ) (fun _ _ => (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at this
      rw [this]
    · rw [← Fin.sum_univ_eq_sum_range (fun x => if n ≤ sOf τ (rC (VM v) lab + x) ∧
          sOf τ (rC (VM v) lab + x) < n + m then cL (VM v) lab (sOf τ (rC (VM v) lab + x) - n + 1) else 0)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hbl]
      split
      · rw [cL_VM v hn]
      · simp

def RD (lab : List ℕ) (q : ℕ) (cho : Fin n → Option (Fin m)) (blo : Fin n → Option ℕ) : Prop :=
  (∀ a c, cho a = some c → lg lab c = 0) ∧ (∀ a a' c, cho a = some c → cho a' = some c → a = a') ∧
  (∀ a b, blo a = some b → cho a ≠ none ∧ 1 ≤ b ∧ b ≤ m ∧ 0 < cL (VM v) lab b ∧ 0 ≤ uL (VM v) lab a b) ∧
  (∀ a a' b, blo a = some b → blo a' = some b → a = a') ∧ (univ.filter (fun a => cho a ≠ none)).card = q

def rowOf (lab : List ℕ) (cho : Fin n → Option (Fin m)) (blo : Fin n → Option ℕ) (a : Fin n) :
    Finset (Fin m) :=
  match cho a with
  | none => ∅
  | some c => insert c (match blo a with | none => ∅ | some b => blk lab b)

/-- rank of an agent among the agents with a chore -/
def rk (cho : Fin n → Option (Fin m)) (a : Fin n) : ℕ :=
  (univ.filter (fun a' : Fin n => a' < a ∧ cho a' ≠ none)).card

omit hn in
theorem rk_lt (cho : Fin n → Option (Fin m)) (a : Fin n) (h : cho a ≠ none) :
    rk cho a < (univ.filter (fun a => cho a ≠ none)).card := by
  apply Finset.card_lt_card
  refine ⟨fun x hx => ?_, fun hs => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.2
  · have := hs (by simp [h] : a ∈ univ.filter (fun a => cho a ≠ none))
    simp at this

omit hn in
theorem rk_inj (cho : Fin n → Option (Fin m)) (a a' : Fin n) (h : cho a ≠ none) (h' : cho a' ≠ none)
    (e : rk cho a = rk cho a') : a = a' := by
  by_contra ne
  rcases lt_or_gt_of_ne ne with hl | hl
  · have : rk cho a < rk cho a' := by
      apply Finset.card_lt_card
      refine ⟨fun x hx => ?_, fun hs => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact ⟨hx.1.trans hl, hx.2⟩
      · have := hs (by simp [hl, h] : a ∈ univ.filter (fun x : Fin n => x < a' ∧ cho x ≠ none))
        simp at this
    omega
  · have : rk cho a' < rk cho a := by
      apply Finset.card_lt_card
      refine ⟨fun x hx => ?_, fun hs => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact ⟨hx.1.trans hl, hx.2⟩
      · have := hs (by simp [hl, h'] : a' ∈ univ.filter (fun x : Fin n => x < a ∧ cho x ≠ none))
        simp at this
    omega

open Classical in
/-- the forced column of each row in the encoding of row data -/
noncomputable def encN (lab : List ℕ) (cho : Fin n → Option (Fin m)) (blo : Fin n → Option ℕ) (i : ℕ) :
    Option ℕ :=
  if i < rC (VM v) lab then
    (if h : ∃ a : Fin n, (cho a).map Fin.val = some ((zsL (VM v) lab).getD i 0) then
      some (Classical.choose h).val else none)
  else if ha : i - rC (VM v) lab < n ∧ i < rC (VM v) lab + n then
    (match cho ⟨i - rC (VM v) lab, ha.1⟩, blo ⟨i - rC (VM v) lab, ha.1⟩ with
      | none, _ => some (i - rC (VM v) lab)
      | some _, some b => some (n + b - 1)
      | some _, none => some (n + m + rk cho ⟨i - rC (VM v) lab, ha.1⟩))
  else none

theorem encN_c (lab : List ℕ) (cho : Fin n → Option (Fin m)) (blo : Fin n → Option ℕ)
    (t : ℕ) (ht : t < rC (VM v) lab) (x : ℕ) (h : encN v lab cho blo t = some x) :
    ∃ a : Fin n, (a : ℕ) = x ∧ (cho a).map Fin.val = some ((zsL (VM v) lab).getD t 0) := by
  unfold encN at h
  rw [if_pos ht] at h
  split at h
  · rename_i hex
    simp only [Option.some.injEq] at h
    exact ⟨_, h, Classical.choose_spec hex⟩
  · simp at h

theorem encN_c1 (lab : List ℕ) (cho : Fin n → Option (Fin m)) (blo : Fin n → Option ℕ)
    (hinj : ∀ a a' c, cho a = some c → cho a' = some c → a = a')
    (t : ℕ) (ht : t < rC (VM v) lab) (a : Fin n) (hc : (cho a).map Fin.val = some ((zsL (VM v) lab).getD t 0)) :
    encN v lab cho blo t = some a := by
  unfold encN
  rw [if_pos ht, dif_pos ⟨a, hc⟩]
  have hs := Classical.choose_spec (⟨a, hc⟩ : ∃ a : Fin n, (cho a).map Fin.val = some ((zsL (VM v) lab).getD t 0))
  congr 2
  generalize Classical.choose (⟨a, hc⟩ : ∃ a : Fin n, (cho a).map Fin.val = some ((zsL (VM v) lab).getD t 0)) = a' at hs
  rcases e1 : cho a with _ | c <;> rcases e2 : cho a' with _ | c' <;> rw [e1] at hc <;> rw [e2] at hs <;>
    simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hc hs
  have : c = c' := Fin.ext (hc.trans hs.symm)
  subst this
  exact hinj a' a c e2 e1

theorem encN_c0 (lab : List ℕ) (cho : Fin n → Option (Fin m)) (blo : Fin n → Option ℕ)
    (t : ℕ) (ht : t < rC (VM v) lab) (h : ∀ a : Fin n, (cho a).map Fin.val ≠ some ((zsL (VM v) lab).getD t 0)) :
    encN v lab cho blo t = none := by
  unfold encN
  rw [if_pos ht, dif_neg (by push Not; exact h)]

theorem encN_o (lab : List ℕ) (cho : Fin n → Option (Fin m)) (blo : Fin n → Option ℕ) (a : Fin n) :
    encN v lab cho blo (rC (VM v) lab + a) =
      match cho a, blo a with
      | none, _ => some a
      | some _, some b => some (n + b - 1)
      | some _, none => some (n + m + rk cho a) := by
  unfold encN
  rw [if_neg (by omega), dif_pos ⟨by omega, by omega⟩]
  have e : (⟨rC (VM v) lab + a - rC (VM v) lab, by omega⟩ : Fin n) = a := Fin.ext (by simp)
  simp only [e, Nat.add_sub_cancel_left]

theorem encN_f (lab : List ℕ) (cho : Fin n → Option (Fin m)) (blo : Fin n → Option ℕ) (i : ℕ)
    (hi : rC (VM v) lab + n ≤ i) : encN v lab cho blo i = none := by
  unfold encN
  rw [if_neg (by omega), dif_neg (by omega)]

theorem encN_cases (lab : List ℕ) (cho : Fin n → Option (Fin m)) (blo : Fin n → Option ℕ)
    (i x : ℕ) (h : encN v lab cho blo i = some x) :
    (i < rC (VM v) lab ∧ ∃ a : Fin n, (a : ℕ) = x ∧ (cho a).map Fin.val = some ((zsL (VM v) lab).getD i 0)) ∨
    (∃ a : Fin n, i = rC (VM v) lab + a ∧ ((cho a = none ∧ x = a) ∨
      (cho a ≠ none ∧ ∃ b, blo a = some b ∧ x = n + b - 1) ∨
      (cho a ≠ none ∧ blo a = none ∧ x = n + m + rk cho a))) := by
  by_cases h1 : i < rC (VM v) lab
  · exact Or.inl ⟨h1, encN_c v hn lab cho blo i h1 x h⟩
  by_cases h2 : i < rC (VM v) lab + n
  · right
    refine ⟨⟨i - rC (VM v) lab, by omega⟩, by simp; omega, ?_⟩
    have e : i = rC (VM v) lab + (⟨i - rC (VM v) lab, by omega⟩ : Fin n) := by simp; omega
    rw [e, encN_o v hn] at h
    generalize (⟨i - rC (VM v) lab, by omega⟩ : Fin n) = a at h ⊢
    rcases hc : cho a with _ | c <;> rcases hb : blo a with _ | b <;> rw [hc, hb] at h <;>
      simp only [Option.some.injEq] at h <;> simp [h, hb]
  · rw [encN_f v hn lab cho blo i (by omega)] at h; simp at h

theorem row_encode (lab : List ℕ) (cho : Fin n → Option (Fin m)) (blo : Fin n → Option ℕ)
    (hrd : RD v lab (rowQ n (rC (VM v) lab)) cho blo) :
    ∃ τ : Equiv.Perm (Fin (rowN (VM v) lab)), Feas (rowEnt (VM v) lab) τ ∧
      ∀ a, rowX lab (zsL (VM v) lab) (sOf τ) a = rowOf lab cho blo a := by
  classical
  obtain ⟨r1, r2, r3, r4, r5⟩ := hrd
  have hN := rowN_eq v hn lab
  have hq := rowQ_le n (rC (VM v) lab)
  have hqn := rowQ_le_n n (rC (VM v) lab) hn
  have hval : ∀ i x, encN v lab cho blo i = some x → x < n + m + rowQ n (rC (VM v) lab) := by
    intro i x h
    rcases encN_cases v hn lab cho blo i x h with ⟨-, a, rfl, -⟩ | ⟨a, -, ⟨-, rfl⟩ | ⟨hc, b, hb, rfl⟩ | ⟨hc, -, rfl⟩⟩
    · omega
    · omega
    · have := (r3 a b hb).2.2.1; omega
    · have := rk_lt cho a hc; omega
  let f : Fin (rowN (VM v) lab) → Option (Fin (rowN (VM v) lab)) := fun i =>
    match encN v lab cho blo i with
    | none => none
    | some x => if h : x < rowN (VM v) lab then some ⟨x, h⟩ else none
  have hbd : ∀ (i : Fin (rowN (VM v) lab)) x, encN v lab cho blo i = some x → x < rowN (VM v) lab :=
    fun i x h => by have := hval i x h; omega
  have hfs : ∀ (i : Fin (rowN (VM v) lab)) x (h : encN v lab cho blo i = some x),
      f i = some ⟨x, hbd i x h⟩ := by
    intro i x h; simp only [f, h]; rw [dif_pos]
  have hfn : ∀ i : Fin (rowN (VM v) lab), encN v lab cho blo i = none → f i = none := by
    intro i h; simp only [f, h]
  have hfi : ∀ i k, f i = some k → encN v lab cho blo i = some k := by
    intro i k h
    simp only [f] at h
    split at h
    · simp at h
    · rename_i x hx
      split at h
      · simp only [Option.some.injEq] at h; subst h; exact hx
      · simp at h
  -- injectivity
  have einj : ∀ i j x, encN v lab cho blo i = some x → encN v lab cho blo j = some x → i = j := by
    intro i j x hi hj
    rcases encN_cases v hn lab cho blo i x hi with ⟨hi1, a, ha, hca⟩ | ⟨a, rfl, ha⟩ <;>
      rcases encN_cases v hn lab cho blo j x hj with ⟨hj1, a', ha', hca'⟩ | ⟨a', rfl, ha'⟩
    · have e : a = a' := Fin.ext (ha.trans ha'.symm)
      subst e
      rw [hca] at hca'
      exact zsL_inj v hn lab i j hi1 hj1 (Option.some.inj hca')
    · rcases ha' with ⟨hn', e⟩ | ⟨-, b, hb, e⟩ | ⟨-, -, e⟩
      · have e : a = a' := Fin.ext (ha.trans e)
        subst e; rw [hn'] at hca; simp at hca
      · have := (r3 a' b hb).2.1; omega
      · omega
    · rcases ha with ⟨hn', e⟩ | ⟨-, b, hb, e⟩ | ⟨-, -, e⟩
      · have e : a' = a := Fin.ext (ha'.trans e)
        subst e; rw [hn'] at hca'; simp at hca'
      · have := (r3 a b hb).2.1; omega
      · omega
    · congr 1
      rcases ha with ⟨h1, e1⟩ | ⟨h1, b, hb, e1⟩ | ⟨h1, hb, e1⟩ <;>
        rcases ha' with ⟨h1', e2⟩ | ⟨h1', b', hb', e2⟩ | ⟨h1', hb', e2⟩
      · omega
      · have := (r3 a' b' hb').2.1; omega
      · omega
      · have := (r3 a b hb).2.1; omega
      · have hbb : b = b' := by have := (r3 a b hb).2.1; have := (r3 a' b' hb').2.1; omega
        subst hbb; exact congrArg Fin.val (r4 a a' b hb hb')
      · have := (r3 a b hb).2.2.1; omega
      · omega
      · have := (r3 a' b' hb').2.2.1; omega
      · exact congrArg Fin.val (rk_inj cho a a' h1 h1' (by omega))
  have hinj : ∀ i j k, f i = some k → f j = some k → i = j := by
    intro i j k hi hj
    exact Fin.ext (einj i j k (hfi i k hi) (hfi j k hj))
  -- counting the chosen chores
  have hchosen : ((Finset.range (rC (VM v) lab)).filter (fun t => encN v lab cho blo t ≠ none)).card =
      rowQ n (rC (VM v) lab) := by
    rw [← r5]
    symm
    let ix : Fin n → ℕ := fun a => if h : ∃ t < rC (VM v) lab, (cho a).map Fin.val = some ((zsL (VM v) lab).getD t 0)
      then Classical.choose h else 0
    have hix : ∀ a, cho a ≠ none → ix a < rC (VM v) lab ∧
        (cho a).map Fin.val = some ((zsL (VM v) lab).getD (ix a) 0) := by
      intro a ha
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp ha
      obtain ⟨t, ht, e⟩ := zsL_surj v hn lab c (r1 a c hc)
      have hex : ∃ t < rC (VM v) lab, (cho a).map Fin.val = some ((zsL (VM v) lab).getD t 0) :=
        ⟨t, ht, by rw [hc, e]; rfl⟩
      simp only [ix, dif_pos hex]
      exact Classical.choose_spec hex
    apply Finset.card_bij (fun a _ => ix a)
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      obtain ⟨h1, h2⟩ := hix a ha
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨h1, by rw [encN_c1 v hn lab cho blo r2 _ h1 a h2]; simp⟩
    · intro a ha a' ha' e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ha'
      obtain ⟨-, h2⟩ := hix a ha; obtain ⟨-, h2'⟩ := hix a' ha'
      rw [e] at h2
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp ha
      obtain ⟨c', hc'⟩ := Option.ne_none_iff_exists'.mp ha'
      rw [hc] at h2; rw [hc'] at h2'
      simp only [Option.map_some, Option.some.injEq] at h2 h2'
      have : c = c' := Fin.ext (h2.trans h2'.symm)
      subst this; exact r2 a a' c hc hc'
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_range] at ht
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp ht.2
      obtain ⟨a, -, hca⟩ := encN_c v hn lab cho blo t ht.1 x hx
      have ha : cho a ≠ none := by intro e; rw [e] at hca; simp at hca
      refine ⟨a, by simp [ha], ?_⟩
      obtain ⟨h1, h2⟩ := hix a ha
      rw [hca] at h2
      exact zsL_inj v hn lab _ _ h1 ht.1 (Option.some.inj h2).symm
  have hcard : (univ.filter fun i : Fin (rowN (VM v) lab) => f i = none ∧ (i : ℕ) < rC (VM v) lab).card =
      (univ.filter fun j : Fin (rowN (VM v) lab) => (∀ i, f i ≠ some j) ∧
        n + m + rowQ n (rC (VM v) lab) ≤ (j : ℕ)).card := by
    have lhs : (univ.filter fun i : Fin (rowN (VM v) lab) => f i = none ∧ (i : ℕ) < rC (VM v) lab).card =
        ((Finset.range (rC (VM v) lab)).filter (fun t => encN v lab cho blo t = none)).card := by
      apply Finset.card_bij (fun (i : Fin (rowN (VM v) lab)) _ => (i : ℕ))
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨hi.2, ?_⟩
        by_contra hne
        obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hne
        rw [hfs i x hx] at hi; simp at hi
      · intro i _ j _ e; exact Fin.ext e
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_range] at ht
        exact ⟨⟨t, by omega⟩, by simp [ht.1, hfn ⟨t, by omega⟩ ht.2], rfl⟩
    have rhs : (univ.filter fun j : Fin (rowN (VM v) lab) => (∀ i, f i ≠ some j) ∧
        n + m + rowQ n (rC (VM v) lab) ≤ (j : ℕ)).card =
        (Finset.Ico (n + m + rowQ n (rC (VM v) lab)) (rowN (VM v) lab)).card := by
      apply Finset.card_bij (fun (j : Fin (rowN (VM v) lab)) _ => (j : ℕ))
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_Ico]; exact ⟨hj.2, j.2⟩
      · intro i _ j _ e; exact Fin.ext e
      · intro c hc
        simp only [Finset.mem_Ico] at hc
        refine ⟨⟨c, hc.2⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun i e => ?_, hc.1⟩
        have := hval i c (hfi i _ e); omega
    have split := Finset.card_filter_add_card_filter_not (s := Finset.range (rC (VM v) lab))
      (fun t => encN v lab cho blo t = none)
    simp only [Finset.card_range, not_not] at split
    have e2 : ((Finset.range (rC (VM v) lab)).filter (fun t => ¬ encN v lab cho blo t = none)) =
        ((Finset.range (rC (VM v) lab)).filter (fun t => encN v lab cho blo t ≠ none)) := rfl
    rw [lhs, rhs, Nat.card_Ico]; rw [e2, hchosen] at split; omega
  obtain ⟨τ, hτ1, hτ2⟩ := extend_perm f hinj (fun i => (i : ℕ) < rC (VM v) lab)
    (fun j => n + m + rowQ n (rC (VM v) lab) ≤ (j : ℕ)) hcard
  -- the column of each row
  have hs_some : ∀ i (hi : i < rowN (VM v) lab) x, encN v lab cho blo i = some x → sOf τ i = x := by
    intro i hi x h
    have := hτ1 ⟨i, hi⟩ _ (hfs ⟨i, hi⟩ x h)
    simp [sOf, hi, this]
  have hs_none : ∀ i (hi : i < rowN (VM v) lab), encN v lab cho blo i = none →
      (i < rC (VM v) lab ↔ n + m + rowQ n (rC (VM v) lab) ≤ sOf τ i) := by
    intro i hi h
    have := hτ2 ⟨i, hi⟩ (hfn ⟨i, hi⟩ h)
    simpa [sOf, hi] using this
  have hcolA : ∀ a : Fin n, ∃ j < rowN (VM v) lab, encN v lab cho blo j ≠ none ∧ sOf τ j = a := by
    intro a
    rcases hc : cho a with _ | c
    · have e := encN_o v hn lab cho blo a
      rw [hc] at e
      exact ⟨rC (VM v) lab + a, by omega, by rw [e]; simp, hs_some _ (by omega) _ e⟩
    · obtain ⟨t, ht, et⟩ := zsL_surj v hn lab c (r1 a c hc)
      have e := encN_c1 v hn lab cho blo r2 t ht a (by rw [hc, et]; rfl)
      exact ⟨t, by omega, by rw [e]; simp, hs_some _ (by omega) _ e⟩
  refine ⟨τ, fun i => ?_, fun a => ?_⟩
  · have hiv : (τ i : ℕ) = sOf τ i := by simp [sOf]
    rw [hiv]
    have hi := i.2
    generalize (i : ℕ) = iv at hi ⊢
    rcases he : encN v lab cho blo iv with _ | x
    · have hs := hs_none iv hi he
      by_cases h1 : iv < rC (VM v) lab
      · have h2 := hs.mp h1
        simp only [rowEnt, nA_VM, mI_VM v hn, rQ_eq v hn, if_pos h1]
        rw [if_neg (by omega), if_pos h2]; rfl
      · have h3 : rC (VM v) lab + n ≤ iv := by
          by_contra h3
          have e := encN_o v hn lab cho blo ⟨iv - rC (VM v) lab, by omega⟩
          simp only [show rC (VM v) lab + (iv - rC (VM v) lab) = iv by omega] at e
          rw [he] at e; split at e <;> simp at e
        have h4 : sOf τ iv < n + m + rowQ n (rC (VM v) lab) := by
          by_contra h4; exact h1 (hs.mpr (by omega))
        have h5 : n ≤ sOf τ iv := by
          by_contra h5
          obtain ⟨j, hj, hjn, hjs⟩ := hcolA ⟨sOf τ iv, by omega⟩
          have := sOf_inj τ j iv hj hi (by rw [hjs])
          subst this; exact hjn he
        simp only [rowEnt, nA_VM, mI_VM v hn, rQ_eq v hn]
        rw [if_neg h1, if_neg (by omega), if_pos ⟨h5, h4⟩]; rfl
    · have hs := hs_some iv hi x he
      rw [hs]
      rcases encN_cases v hn lab cho blo iv x he with ⟨h1, a, rfl, -⟩ | ⟨a, rfl, ha⟩
      · simp only [rowEnt, nA_VM, mI_VM v hn, rQ_eq v hn, if_pos h1, if_pos a.2]; rfl
      · simp only [rowEnt, nA_VM, mI_VM v hn, rQ_eq v hn]
        rw [if_neg (by omega), if_pos (by omega)]
        simp only [show rC (VM v) lab + a - rC (VM v) lab = a by omega]
        rcases ha with ⟨-, rfl⟩ | ⟨-, b, hb, rfl⟩ | ⟨hc, -, rfl⟩
        · rw [if_pos rfl]; rfl
        · obtain ⟨-, hb1, hb2, hb3, hb4⟩ := r3 a b hb
          rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩,
            show n + b - 1 - n + 1 = b by omega, if_pos ⟨hb3, hb4⟩]; rfl
        · have := rk_lt cho a hc
          rw [if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩]; rfl
  · rw [rowX_eq]
    have hCh : Ch v lab (sOf τ) a = match cho a with | none => ∅ | some c => {c} := by
      ext g
      simp only [Ch, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t, ht, e, hs⟩
        rcases he : encN v lab cho blo t with _ | x
        · have := (hs_none t (by omega) he).mp ht; omega
        · obtain ⟨a', ha', hca⟩ := encN_c v hn lab cho blo t ht x he
          have e2 := hs_some t (by omega) x he
          have : a' = a := Fin.ext (by omega)
          subst this
          rcases hc : cho a' with _ | c
          · rw [hc] at hca; simp at hca
          · rw [hc] at hca
            simp only [Option.map_some, Option.some.injEq] at hca
            simp only [Finset.mem_singleton]; exact Fin.ext (by rw [hca, e])
      · intro hg
        rcases hc : cho a with _ | c
        · rw [hc] at hg; simp at hg
        · rw [hc] at hg; simp only [Finset.mem_singleton] at hg; subst hg
          obtain ⟨t, ht, et⟩ := zsL_surj v hn lab g (r1 a g hc)
          have e := encN_c1 v hn lab cho blo r2 t ht a (by rw [hc, et]; rfl)
          exact ⟨t, ht, et, hs_some t (by omega) _ e⟩
    have hBl : Bl v lab (sOf τ) a = match cho a, blo a with | some _, some b => blk lab b | _, _ => ∅ := by
      have e := encN_o v hn lab cho blo a
      have hs := hs_some (rC (VM v) lab + a) (by omega)
      unfold Bl
      rcases hc : cho a with _ | c <;> rcases hb : blo a with _ | b <;> rw [hc, hb] at e <;>
        rw [hs _ e] <;> simp only
      · rw [if_neg (by omega)]
      · rw [if_neg (by omega)]
      · have := rk_lt cho a (by rw [hc]; simp); rw [if_neg (by omega)]
      · obtain ⟨-, hb1, hb2, -⟩ := r3 a b hb
        rw [if_pos ⟨by omega, by omega⟩, show n + b - 1 - n + 1 = b by omega]
    rw [hCh, hBl, rowOf]
    rcases hc : cho a with _ | c <;> rcases hb : blo a with _ | b <;> simp only [Finset.union_empty]
    · rw [Finset.insert_eq, Finset.union_empty]
    · rw [Finset.insert_eq]

omit hn in
theorem Ps_disj (lab : List ℕ) (S T : Finset (Fin m)) (hS : S ∈ Ps lab) (hT : T ∈ Ps lab) (ne : S ≠ T) :
    Disjoint S T := by
  rw [Finset.disjoint_left]; intro g h1 h2
  exact ne ((plain_Ps lab).1 g S hS h1 T hT h2)

open Classical in
noncomputable def choOf (lab : List ℕ) (Y : Fin n → Finset (Fin m)) (a : Fin n) : Option (Fin m) :=
  if h : ∃ c : Fin m, c ∈ Y a ∧ lg lab c = 0 then some (Classical.choose h) else none

open Classical in
noncomputable def bloOf (lab : List ℕ) (Y : Fin n → Finset (Fin m)) (a : Fin n) : Option ℕ :=
  if h : ∃ b, (1 ≤ b ∧ b ≤ m) ∧ (blk (m := m) lab b).Nonempty ∧ blk lab b ⊆ Y a ∧ 0 ≤ qU v a (blk lab b)
  then some (Classical.choose h) else none

theorem row_norm_agent (lab : List ℕ)
    (hOne : ∀ a : Fin n, ∀ b b', (1 ≤ b ∧ b ≤ m) → (blk (m := m) lab b).Nonempty → 0 ≤ qU v a (blk lab b) →
      (1 ≤ b' ∧ b' ≤ m) → (blk (m := m) lab b').Nonempty → 0 ≤ qU v a (blk lab b') → b = b')
    (Y : Fin n → Finset (Fin m)) (a : Fin n) (hY : Y a = ∅ ∨ Obj (Zs lab) (Ps lab) (Y a)) :
    qU v a (Y a) ≤ qU v a (rowOf lab (choOf lab Y) (bloOf v lab Y) a) ∧
      (qU v a (Y a) = qU v a (rowOf lab (choOf lab Y) (bloOf v lab Y) a) →
        Y a = rowOf lab (choOf lab Y) (bloOf v lab Y) a) := by
  classical
  rcases hY with h0 | ⟨c, hc, U, hU, hYa⟩
  · have : choOf lab Y a = none := by
      simp only [choOf]; rw [dif_neg]; rw [h0]; simp
    simp only [rowOf, this, h0]; simp
  have hcz : lg lab c = 0 := by simpa [Zs, blk] using hc
  have hcY : c ∈ Y a := by rw [hYa]; exact Finset.mem_insert_self _ _
  -- chores of Y a
  have hchore : ∀ g ∈ Y a, lg lab g = 0 → g = c := by
    intro g hg hz
    rw [hYa] at hg
    rcases Finset.mem_insert.mp hg with h | h
    · exact h
    · obtain ⟨S, hS, hgS⟩ := Finset.mem_biUnion.mp h
      obtain ⟨b, hb, -, rfl⟩ := (mem_Ps lab S).mp (hU hS)
      simp only [id] at hgS
      rw [mem_blk] at hgS; omega
  have hcho : choOf lab Y a = some c := by
    simp only [choOf]
    have hex : ∃ c : Fin m, c ∈ Y a ∧ lg lab c = 0 := ⟨c, hcY, hcz⟩
    rw [dif_pos hex]
    have := Classical.choose_spec hex
    rw [hchore _ this.1 this.2]
  -- the blocks inside Y a
  have hblkY : ∀ S ∈ Ps lab, S ⊆ Y a → S ∈ U := by
    intro S hS hsub
    obtain ⟨b, hb, ⟨g, hg⟩, rfl⟩ := (mem_Ps lab S).mp hS
    have hgY := hsub hg
    rw [hYa] at hgY
    rcases Finset.mem_insert.mp hgY with h | h
    · subst h; rw [mem_blk] at hg; omega
    · obtain ⟨T, hT, hgT⟩ := Finset.mem_biUnion.mp h
      have := (plain_Ps lab).1 g _ hS hg T (hU hT) hgT
      rw [this]; exact hT
  set Y' := rowOf lab (choOf lab Y) (bloOf v lab Y) a with hY'
  have hsub : Y' ⊆ Y a := by
    rw [hY', rowOf, hcho]
    intro g hg
    rcases Finset.mem_insert.mp hg with h | h
    · rw [h]; exact hcY
    · simp only [bloOf] at h
      by_cases hex : ∃ b, (1 ≤ b ∧ b ≤ m) ∧ (blk (m := m) lab b).Nonempty ∧ blk lab b ⊆ Y a ∧ 0 ≤ qU v a (blk lab b)
      · rw [dif_pos hex] at h; exact (Classical.choose_spec hex).2.2.1 h
      · rw [dif_neg hex] at h; simp at h
  let NB := (Ps lab).filter (fun S => S ⊆ Y a ∧ qU v a S < 0)
  have hD : Y a \ Y' = NB.biUnion id := by
    ext g
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_filter, id, NB]
    constructor
    · rintro ⟨hg, hg'⟩
      have hg2 := hg
      rw [hYa] at hg2
      rcases Finset.mem_insert.mp hg2 with h | h
      · subst h; exfalso; apply hg'; rw [hY', rowOf, hcho]; exact Finset.mem_insert_self _ _
      obtain ⟨S, hS, hgS⟩ := Finset.mem_biUnion.mp h
      have hSY : S ⊆ Y a := fun x hx => by
        rw [hYa]; exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨S, hS, hx⟩)
      refine ⟨S, ⟨hU hS, hSY, ?_⟩, hgS⟩
      by_contra hneg; push Not at hneg
      obtain ⟨b, hb, hne, rfl⟩ := (mem_Ps lab S).mp (hU hS)
      apply hg'
      rw [hY', rowOf, hcho]
      simp only [bloOf]
      have hex : ∃ b, (1 ≤ b ∧ b ≤ m) ∧ (blk (m := m) lab b).Nonempty ∧ blk lab b ⊆ Y a ∧ 0 ≤ qU v a (blk lab b) :=
        ⟨b, hb, hne, hSY, hneg⟩
      rw [dif_pos hex]
      have hs := Classical.choose_spec hex
      have := hOne a _ _ hs.1 hs.2.1 hs.2.2.2 hb hne hneg
      apply Finset.mem_insert_of_mem; rw [this]; exact hgS
    · rintro ⟨S, ⟨hS, hSY, hneg⟩, hgS⟩
      refine ⟨hSY hgS, fun hg' => ?_⟩
      rw [hY', rowOf, hcho] at hg'
      rcases Finset.mem_insert.mp hg' with h | h
      · subst h
        obtain ⟨b, hb, -, rfl⟩ := (mem_Ps lab S).mp hS
        rw [mem_blk] at hgS; omega
      · simp only [bloOf] at h
        by_cases hex : ∃ b, (1 ≤ b ∧ b ≤ m) ∧ (blk (m := m) lab b).Nonempty ∧ blk lab b ⊆ Y a ∧ 0 ≤ qU v a (blk lab b)
        · rw [dif_pos hex] at h
          have hs := Classical.choose_spec hex
          have hmem : blk lab (Classical.choose hex) ∈ Ps lab :=
            (mem_Ps lab _).mpr ⟨_, hs.1, hs.2.1, rfl⟩
          have := (plain_Ps lab).1 g _ hmem h S hS hgS
          rw [← this] at hneg; linarith [hs.2.2.2]
        · rw [dif_neg hex] at h; simp at h
  have hsum : qU v a (Y a) = qU v a Y' + ∑ S ∈ NB, qU v a S := by
    have e1 : qU v a (Y a) = qU v a Y' + qU v a (Y a \ Y') := by
      unfold qU; rw [← Finset.sum_sdiff hsub]; ring
    rw [e1, hD]
    congr 1
    unfold qU
    rw [Finset.sum_biUnion]
    · rfl
    · intro S hS T hT ne
      exact Ps_disj lab S T (Finset.mem_filter.mp hS).1 (Finset.mem_filter.mp hT).1 ne
  have hnp : ∑ S ∈ NB, qU v a S ≤ 0 :=
    Finset.sum_nonpos (fun S hS => (Finset.mem_filter.mp hS).2.2.le)
  refine ⟨by linarith, fun he => ?_⟩
  have hz : ∑ S ∈ NB, qU v a S = 0 := by linarith
  have hNB : NB = ∅ := by
    by_contra hne
    have := Finset.sum_neg (fun S hS => (Finset.mem_filter.mp hS).2.2) (Finset.nonempty_iff_ne_empty.mpr hne)
    linarith
  apply Finset.Subset.antisymm _ hsub
  intro g hg
  by_contra hg'
  have : g ∈ Y a \ Y' := Finset.mem_sdiff.mpr ⟨hg, hg'⟩
  rw [hD, hNB] at this; simp at this

theorem row_rd (lab : List ℕ) (q : ℕ) (Y : Fin n → Finset (Fin m))
    (hY : Row (Agent := Fin n) (Zs (m := m) lab) (Ps lab) q Y) :
    RD v lab q (choOf lab Y) (bloOf v lab Y) := by
  classical
  obtain ⟨hobj, hdis, hcnt⟩ := hY
  have cho_spec : ∀ a c, choOf lab Y a = some c → c ∈ Y a ∧ lg lab c = 0 := by
    intro a c h
    simp only [choOf] at h
    split at h
    · rename_i hex; simp only [Option.some.injEq] at h; subst h; exact Classical.choose_spec hex
    · simp at h
  have cho_ne : ∀ a, choOf lab Y a ≠ none ↔ Y a ≠ ∅ := by
    intro a
    constructor
    · intro h e
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp h
      have := (cho_spec a c hc).1; rw [e] at this; simp at this
    · intro h
      rcases hobj a with e | ⟨c, hc, U, hU, hYa⟩
      · exact absurd e h
      · simp only [choOf]
        rw [dif_pos ⟨c, by rw [hYa]; exact Finset.mem_insert_self _ _, by simpa [Zs, blk] using hc⟩]
        simp
  refine ⟨fun a c h => (cho_spec a c h).2, fun a a' c h h' => ?_, fun a b h => ?_, fun a a' b h h' => ?_, ?_⟩
  · by_contra ne
    exact Finset.disjoint_left.mp (hdis a a' ne) (cho_spec a c h).1 (cho_spec a' c h').1
  · simp only [bloOf] at h
    split at h
    · rename_i hex
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨hb, hne, hsub, hnn⟩ := Classical.choose_spec hex
      refine ⟨(cho_ne a).mpr (fun e => by
        obtain ⟨g, hg⟩ := hne; have := hsub hg; rw [e] at this; simp at this), hb.1, hb.2, ?_, ?_⟩
      · rw [cL_VM v hn]; exact Finset.card_pos.mpr hne
      · rw [uL_VM v hn]; exact hnn
    · simp at h
  · simp only [bloOf] at h h'
    split at h <;> split at h' <;> simp only [Option.some.injEq, reduceCtorEq] at h h'
    rename_i hex hex'
    subst h; 
    obtain ⟨-, ⟨g, hg⟩, hsub, -⟩ := Classical.choose_spec hex
    obtain ⟨-, -, hsub', -⟩ := Classical.choose_spec hex'
    rw [h'] at hsub'
    by_contra ne
    exact Finset.disjoint_left.mp (hdis a a' ne) (hsub hg) (hsub' hg)
  · rw [← hcnt]; congr 1; ext a; simp [cho_ne a]

omit hn in
theorem rowX_congr (lab zs : List ℕ) (s s' : ℕ → ℕ) (h : ∀ i < zs.length + n, s i = s' i) :
    rowX (n := n) (m := m) lab zs s = rowX lab zs s' := by
  funext a
  unfold rowX
  congr 1
  · ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, ht, e, hs⟩; exact ⟨t, ht, e, by rw [← h t (by omega)]; exact hs⟩
    · rintro ⟨t, ht, e, hs⟩; exact ⟨t, ht, e, by rw [h t (by omega)]; exact hs⟩
  · rw [h _ (by omega)]

theorem row_best {solve : Solver} (hS : SolveSpec solve) (lab : List ℕ)
    (hOne : ∀ a : Fin n, ∀ b b', (1 ≤ b ∧ b ≤ m) → (blk (m := m) lab b).Nonempty → 0 ≤ qU v a (blk lab b) →
      (1 ≤ b' ∧ b' ≤ m) → (blk (m := m) lab b').Nonempty → 0 ≤ qU v a (blk lab b') → b = b') :
    BestRow (Mo v) (Zs (m := m) lab) (Ps lab) (rowQ n (rC (VM v) lab))
      (rowX lab (zsL (VM v) lab) (fun i => (rowSol solve (VM v) lab).getD i 0)) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hN := rowN_eq v hn lab
  have hq := rowQ_le n (rC (VM v) lab)
  have hqn := rowQ_le_n n (rC (VM v) lab) hn
  have hC := zsL_len v hn lab
  -- feasibility
  obtain ⟨Y0, hY0⟩ := rowExists (Agent := Fin n) (Zs (m := m) lab) (Ps lab) (rowQ n (rC (VM v) lab))
    (by simpa using hqn) (by omega)
  obtain ⟨τ0, hτ0, -⟩ := row_encode v hn lab _ _ (row_rd v hn lab _ Y0 hY0)
  obtain ⟨σ, hsol, hfσ, hopt⟩ := gadget_spec hS _ (rowEnt (VM v) lab) ⟨τ0, hτ0⟩
  have hX : rowX (n := n) (m := m) lab (zsL (VM v) lab) (fun i => (rowSol solve (VM v) lab).getD i 0) =
      rowX lab (zsL (VM v) lab) (sOf σ) := by
    apply rowX_congr
    intro i hi
    have := hsol ⟨i, by unfold rC at hN; omega⟩
    simp only [sOf, show i < rowN (VM v) lab by unfold rC at hN; omega, dif_pos]
    exact this
  rw [hX]
  obtain ⟨vσ, cσ⟩ := row_val v hn lab σ hfσ
  refine ⟨row_decode_row v hn lab σ hfσ, fun Y hY => ?_⟩
  obtain ⟨τ, hfτ, hτX⟩ := row_encode v hn lab _ _ (row_rd v hn lab _ Y hY)
  obtain ⟨vτ, cτ⟩ := row_val v hn lab τ hfτ
  simp only [hτX] at vτ cτ
  have hnorm := fun a => row_norm_agent v hn lab hOne Y a (hY.1 a)
  set Y' := rowOf lab (choOf lab Y) (bloOf v lab Y)
  have hle : ∑ a, qU v a (Y a) ≤ ∑ a, qU v a (Y' a) := Finset.sum_le_sum fun a _ => (hnorm a).1
  simp only [util_qU, ← Rat.cast_sum]
  rcases hopt τ hfτ with h | ⟨h, h'⟩
  · rw [vτ, vσ] at h
    exact ⟨by exact_mod_cast hle.trans h.le, fun e => by
      have : (∑ a, qU v a (Y a)) = ∑ a, qU v a (rowX lab (zsL (VM v) lab) (sOf σ) a) := by exact_mod_cast e
      linarith⟩
  · rw [vτ, vσ] at h
    rw [cτ, cσ] at h'
    refine ⟨by exact_mod_cast hle.trans h.le, fun e => ?_⟩
    have e' : (∑ a, qU v a (Y a)) = ∑ a, qU v a (rowX lab (zsL (VM v) lab) (sOf σ) a) := by exact_mod_cast e
    have heq : ∑ a, qU v a (Y a) = ∑ a, qU v a (Y' a) := by linarith
    have hall : ∀ a, Y a = Y' a := by
      have := (Finset.sum_eq_sum_iff_of_le (fun a _ => (hnorm a).1)).mp heq
      exact fun a => (hnorm a).2 (this a (Finset.mem_univ _))
    simp only [hall]; exact h'

end

end MixedEFM.PolyAlg


-- ===== RowsLoop =====

open MixedEFM MixedEFM.Alg Finset

namespace MixedEFM.PolyAlg

def labR (V : Mat) (L own : List ℕ) : List ℕ :=
  (List.range (mI V)).map (fun g => if lg own g = 0 then lg L g else mI V + 1)

def rowPick (V : Mat) (R sol : List ℕ) (g : ℕ) : ℕ :=
  if lg R g = 0 then
    (((List.range (rC V R)).filter (fun t => decide ((zsL V R).getD t 0 = g) && decide (sol.getD t 0 < nA V))).map
      (fun t => sol.getD t 0 + 1)).headD 0
  else (((List.range (nA V)).filter (fun a => decide (sol.getD (rC V R + a) 0 = nA V + lg R g - 1))).map
      (· + 1)).headD 0

def rowsRound (solve : Solver) (V : Mat) (L own : List ℕ) : List ℕ :=
  (List.range (mI V)).map (fun g => if lg own g = 0 then
    rowPick V (labR V L own) (rowSol solve V (labR V L own)) g else lg own g)

theorem headD_filter_one (l : List ℕ) (p : ℕ → Bool) (f : ℕ → ℕ) (t : ℕ) (ht : t ∈ l) (hp : p t = true)
    (hu : ∀ x ∈ l, p x = true → x = t) : ((l.filter p).map f).headD 0 = f t := by
  rcases hl : l.filter p with _ | ⟨x, r⟩
  · have : t ∈ l.filter p := List.mem_filter.mpr ⟨ht, hp⟩
    rw [hl] at this; simp at this
  · have hx : x ∈ l.filter p := by rw [hl]; simp
    rw [List.mem_filter] at hx
    simp [hu x hx.1 hx.2]

theorem headD_filter_none (l : List ℕ) (p : ℕ → Bool) (f : ℕ → ℕ) (h : ∀ x ∈ l, p x = false) :
    ((l.filter p).map f).headD 0 = 0 := by
  rw [List.filter_eq_nil_iff.mpr (fun x hx => by simp [h x hx])]; rfl

section
variable {n m : ℕ} (v : Fin n → Fin m → ℚ) (hn : 0 < n)
include hn

theorem lg_labR (L own : List ℕ) (g : ℕ) (hg : g < m) :
    lg (labR (VM v) L own) g = if lg own g = 0 then lg L g else m + 1 := by
  simp [labR, lg, List.getD_eq_getElem?_getD, mI_VM v hn, hg]

theorem len_labR (L own : List ℕ) : (labR (VM v) L own).length = m := by simp [labR, mI_VM v hn]

theorem len_rowsRound (solve : Solver) (L own : List ℕ) : (rowsRound solve (VM v) L own).length = m := by
  simp [rowsRound, mI_VM v hn]

theorem lg_rowsRound (solve : Solver) (L own : List ℕ) (g : ℕ) (hg : g < m) :
    lg (rowsRound solve (VM v) L own) g = if lg own g = 0 then
      rowPick (VM v) (labR (VM v) L own) (rowSol solve (VM v) (labR (VM v) L own)) g else lg own g := by
  simp [rowsRound, lg, List.getD_eq_getElem?_getD, mI_VM v hn, hg]

/-- round characterization: an unassigned item gets the agent whose decoded bundle contains it -/
theorem rowPick_spec (solve : Solver) (hS : SolveSpec solve) (R : List ℕ) (hR : ∀ g : Fin m, lg R g ≤ m + 1)
    (hOne : ∀ a : Fin n, ∀ b b', (1 ≤ b ∧ b ≤ m) → (blk (m := m) R b).Nonempty → 0 ≤ qU v a (blk R b) →
      (1 ≤ b' ∧ b' ≤ m) → (blk (m := m) R b').Nonempty → 0 ≤ qU v a (blk R b') → b = b')
    (g : Fin m) (hg : lg R g ≤ m) :
    let X := rowX (n := n) (m := m) R (zsL (VM v) R) (fun i => (rowSol solve (VM v) R).getD i 0)
    (∀ a : Fin n, g ∈ X a → rowPick (VM v) R (rowSol solve (VM v) R) g = a + 1) ∧
    ((∀ a : Fin n, g ∉ X a) → rowPick (VM v) R (rowSol solve (VM v) R) g = 0) := by
  intro X
  have hbest := row_best v hn hS R hOne
  have hdis := hbest.1.2.1
  set sol := rowSol solve (VM v) R
  have hN := rowN_eq v hn R
  -- sol agrees with an injective function on [0, N)
  obtain ⟨σ, hsol, -, -⟩ := gadget_spec hS _ (rowEnt (VM v) R)
    (by
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      obtain ⟨Y0, hY0⟩ := rowExists (Agent := Fin n) (Zs (m := m) R) (Ps R) (rowQ n (rC (VM v) R))
        (by simpa using rowQ_le_n n (rC (VM v) R) hn) (by have := rowQ_le n (rC (VM v) R); have := zsL_len v hn R; omega)
      obtain ⟨τ0, hτ0, -⟩ := row_encode v hn R _ _ (row_rd v hn R _ Y0 hY0)
      exact ⟨τ0, hτ0⟩)
  have hsinj : ∀ i j, i < rowN (VM v) R → j < rowN (VM v) R → sol.getD i 0 = sol.getD j 0 → i = j := by
    intro i j hi hj e
    have h1 : sol.getD i 0 = σ ⟨i, hi⟩ := hsol ⟨i, hi⟩
    have h2 : sol.getD j 0 = σ ⟨j, hj⟩ := hsol ⟨j, hj⟩
    rw [h1, h2] at e
    have := σ.injective (Fin.ext e)
    simpa using congrArg Fin.val this
  have memX : ∀ a : Fin n, g ∈ X a ↔ (∃ t < rC (VM v) R, (zsL (VM v) R).getD t 0 = g ∧ sol.getD t 0 = a) ∨
      (n ≤ sol.getD (rC (VM v) R + a) 0 ∧ sol.getD (rC (VM v) R + a) 0 < n + m ∧
        lg R g = sol.getD (rC (VM v) R + a) 0 - n + 1) := by
    intro a
    simp only [X, rowX, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    apply or_congr (by rfl)
    split
    · rw [mem_blk]; rename_i h; exact ⟨fun e => ⟨h.1, h.2, e⟩, fun e => e.2.2⟩
    · simp only [Finset.notMem_empty, false_iff]; rename_i h; exact fun e => h ⟨e.1, e.2.1⟩
  by_cases h0 : lg R g = 0
  · obtain ⟨tg, htg, etg⟩ := zsL_surj v hn R g h0
    have chore_mem : ∀ a : Fin n, g ∈ X a ↔ sol.getD tg 0 = a := by
      intro a
      rw [memX]
      constructor
      · rintro (⟨t, ht, e, hs⟩ | ⟨-, -, e⟩)
        · have := zsL_inj v hn R t tg ht htg (by rw [e, etg]); subst this; exact hs
        · omega
      · intro hs; exact Or.inl ⟨tg, htg, etg, hs⟩
    have hu : ∀ x ∈ List.range (rC (VM v) R), (decide ((zsL (VM v) R).getD x 0 = g) && decide (sol.getD x 0 < nA (VM v))) = true → x = tg := by
      intro x hx hp
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_range] at hp hx
      exact zsL_inj v hn R x tg hx htg (by rw [hp.1, etg])
    constructor
    · intro a ha
      have hs := (chore_mem a).mp ha
      unfold rowPick; rw [if_pos h0]
      rw [headD_filter_one _ _ _ tg (List.mem_range.mpr htg)
        (by simp only [Bool.and_eq_true, decide_eq_true_eq, nA_VM]; exact ⟨etg, hs ▸ a.2⟩) hu, hs]
    · intro hno
      unfold rowPick; rw [if_pos h0]
      apply headD_filter_none
      intro x hx
      simp only [List.mem_range] at hx
      by_contra hp
      simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq, nA_VM] at hp
      have := zsL_inj v hn R x tg hx htg (by rw [hp.1, etg]); subst this
      exact hno ⟨sol.getD x 0, hp.2⟩ ((chore_mem _).mpr rfl)
  · have blk_mem : ∀ a : Fin n, g ∈ X a ↔ sol.getD (rC (VM v) R + a) 0 = n + lg R g - 1 := by
      intro a
      rw [memX]
      constructor
      · rintro (⟨t, ht, e, -⟩ | ⟨h1, h2, e⟩)
        · have := (zsL_get v hn R t ht).2; rw [e] at this; exact absurd this h0
        · omega
      · intro e; right; refine ⟨by omega, by omega, by omega⟩
    have hu : ∀ (a : Fin n) (x : ℕ), x ∈ List.range (nA (VM v)) →
        decide (sol.getD (rC (VM v) R + x) 0 = nA (VM v) + lg R g - 1) = true → x = a →
        True := fun _ _ _ _ _ => trivial
    constructor
    · intro a ha
      have hs := (blk_mem a).mp ha
      unfold rowPick; rw [if_neg h0]
      refine headD_filter_one _ _ _ a (by simp [nA_VM])
        (by simp only [decide_eq_true_eq, nA_VM]; exact hs) ?_
      intro x hx hp
      simp only [List.mem_range, nA_VM, decide_eq_true_eq] at hx hp
      have := hsinj (rC (VM v) R + x) (rC (VM v) R + a) (by omega) (by omega) (by rw [hp, hs])
      omega
    · intro hno
      unfold rowPick; rw [if_neg h0]
      apply headD_filter_none
      intro x hx
      simp only [List.mem_range, nA_VM] at hx
      by_contra hp
      simp only [Bool.not_eq_false, decide_eq_true_eq] at hp
      exact hno ⟨x, hx⟩ ((blk_mem _).mpr (by simpa [nA_VM] using hp))

def AtomR (L own : List ℕ) : Prop :=
  ∀ g g' : Fin m, lg L g = lg L g' → 1 ≤ lg L g → (lg own g = 0 ↔ lg own g' = 0)

theorem oneNN_hOne (L : List ℕ) (h : OneNN v L) :
    ∀ a : Fin n, ∀ b b', (1 ≤ b ∧ b ≤ m) → (blk (m := m) L b).Nonempty → 0 ≤ qU v a (blk L b) →
      (1 ≤ b' ∧ b' ≤ m) → (blk (m := m) L b').Nonempty → 0 ≤ qU v a (blk L b') → b = b' := by
  intro a b b' hb hne hu hb' hne' hu'
  have m1 := (mem_nnL v hn L a b).mpr ⟨hb, hne, hu⟩
  have m2 := (mem_nnL v hn L a b').mpr ⟨hb', hne', hu'⟩
  have hl := h a
  rcases hl' : nnL (VM v) L a with _ | ⟨x, _ | ⟨y, t⟩⟩
  · rw [hl'] at m1; simp at m1
  · rw [hl'] at m1 m2; simp at m1 m2; rw [m1, m2]
  · rw [hl'] at hl; simp at hl

theorem blk_labR (L own : List ℕ) (b : ℕ) (hb : b ≤ m) :
    blk (m := m) (labR (VM v) L own) b = univ.filter (fun g : Fin m => lg own g = 0 ∧ lg L g = b) := by
  ext g
  simp only [mem_blk, lg_labR v hn L own g g.2, Finset.mem_filter, Finset.mem_univ, true_and]
  split <;> simp_all <;> omega

/-- facts about the current labels under atomicity -/
theorem labR_facts (L own : List ℕ) (hLle : ∀ g : Fin m, lg L g ≤ m) (hat : AtomR (m := m) L own) :
    Zs (m := m) (labR (VM v) L own) ⊆ Zs L ∧ Ps (m := m) (labR (VM v) L own) ⊆ Ps L ∧
    (∀ b, 1 ≤ b → b ≤ m → (blk (m := m) (labR (VM v) L own) b).Nonempty →
      blk (m := m) (labR (VM v) L own) b = blk L b) ∧
    (∀ g : Fin m, lg own g = 0 → g ∈ region (Zs (m := m) (labR (VM v) L own)) (Ps (labR (VM v) L own))) ∧
    (∀ g : Fin m, g ∈ region (Zs (m := m) (labR (VM v) L own)) (Ps (labR (VM v) L own)) → lg own g = 0) := by
  have hb : ∀ b, 1 ≤ b → b ≤ m → (blk (m := m) (labR (VM v) L own) b).Nonempty →
      blk (m := m) (labR (VM v) L own) b = blk L b := by
    intro b hb1 hb2 ⟨g, hg⟩
    rw [blk_labR v hn L own b hb2] at hg ⊢
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    ext g'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_blk]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨(hat g g' (hg.2.trans h.symm) (by omega)).mp hg.1, h⟩
  refine ⟨fun g hg => ?_, fun S hS => ?_, hb, fun g hg => ?_, fun g hg => ?_⟩
  · simp only [Zs, mem_blk, lg_labR v hn L own g g.2] at hg ⊢
    split at hg
    · exact hg
    · omega
  · obtain ⟨b, hbm, hne, rfl⟩ := (mem_Ps _ S).mp hS
    have e := hb b hbm.1 hbm.2 hne
    rw [e] at hne ⊢
    exact (mem_Ps _ _).mpr ⟨b, hbm, hne, rfl⟩
  · simp only [region, Finset.mem_union, Finset.mem_biUnion, id]
    by_cases h0 : lg L g = 0
    · left; simp only [Zs, mem_blk, lg_labR v hn L own g g.2, if_pos hg, h0]
    · right
      refine ⟨blk (labR (VM v) L own) (lg L g), (mem_Ps _ _).mpr ⟨lg L g, ⟨by omega, hLle g⟩, ⟨g, ?_⟩, rfl⟩, ?_⟩ <;>
        simp only [mem_blk, lg_labR v hn L own g g.2, if_pos hg]
  · simp only [region, Finset.mem_union, Finset.mem_biUnion, id] at hg
    rcases hg with h | ⟨S, hS, hgS⟩
    · simp only [Zs, mem_blk, lg_labR v hn L own g g.2] at h
      split at h
      · assumption
      · omega
    · obtain ⟨b, hbm, -, rfl⟩ := (mem_Ps _ S).mp hS
      rw [mem_blk, lg_labR v hn L own g g.2] at hgS
      split at hgS
      · assumption
      · omega

theorem labR_legal (L own : List ℕ) (hLle : ∀ g : Fin m, lg L g ≤ m) (hat : AtomR (m := m) L own)
    (hLeg : Legal (Mo v) (Zs (m := m) L) (Ps L)) :
    Legal (Mo v) (Zs (m := m) (labR (VM v) L own)) (Ps (labR (VM v) L own)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨h1, h2, -⟩ := labR_facts v hn L own hLle hat
  exact legalSub hLeg h1 h2

theorem labR_one (L own : List ℕ) (hLle : ∀ g : Fin m, lg L g ≤ m) (hat : AtomR (m := m) L own) (hOneL : OneNN v L) :
    ∀ a : Fin n, ∀ b b', (1 ≤ b ∧ b ≤ m) → (blk (m := m) (labR (VM v) L own) b).Nonempty →
      0 ≤ qU v a (blk (labR (VM v) L own) b) →
      (1 ≤ b' ∧ b' ≤ m) → (blk (m := m) (labR (VM v) L own) b').Nonempty →
      0 ≤ qU v a (blk (labR (VM v) L own) b') → b = b' := by
  obtain ⟨-, -, hb, -⟩ := labR_facts v hn L own hLle hat
  intro a b b' h1 h2 h3 h4 h5 h6
  have e1 := hb b h1.1 h1.2 h2
  have e2 := hb b' h4.1 h4.2 h5
  rw [e1] at h2 h3
  rw [e2] at h5 h6
  exact oneNN_hOne v hn L hOneL a b b' h1 h2 h3 h4 h5 h6

omit hn in
def rX (solve : Solver) (L own : List ℕ) : Fin n → Finset (Fin m) :=
  rowX (labR (VM v) L own) (zsL (VM v) (labR (VM v) L own))
    (fun i => (rowSol solve (VM v) (labR (VM v) L own)).getD i 0)

theorem rX_unassigned (solve : Solver) (L own : List ℕ) (a : Fin n) (g : Fin m) (h : g ∈ rX v solve L own a) :
    lg own g = 0 := by
  simp only [rX, rowX, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h
  rcases h with ⟨t, ht, e, -⟩ | h
  · have := (zsL_get v hn _ t ht).2
    rw [e, lg_labR v hn L own g g.2] at this
    split at this
    · assumption
    · omega
  · split at h
    · rw [mem_blk, lg_labR v hn L own g g.2] at h
      split at h
      · assumption
      · omega
    · simp at h

theorem round_char {solve : Solver} (hS : SolveSpec solve) (L own : List ℕ) (hLle : ∀ g : Fin m, lg L g ≤ m)
    (hat : AtomR (m := m) L own) (hOneL : OneNN v L) :
    (∀ g : Fin m, lg own g ≠ 0 → lg (rowsRound solve (VM v) L own) g = lg own g) ∧
    (∀ (g : Fin m) (a : Fin n), g ∈ rX v solve L own a → lg (rowsRound solve (VM v) L own) g = a + 1) ∧
    (∀ g : Fin m, lg own g = 0 → (∀ a, g ∉ rX v solve L own a) → lg (rowsRound solve (VM v) L own) g = 0) := by
  have hR : ∀ g : Fin m, lg (labR (VM v) L own) g ≤ m + 1 := fun g => by
    rw [lg_labR v hn L own g g.2]; split
    · have := hLle g; omega
    · omega
  have hone := labR_one v hn L own hLle hat hOneL
  refine ⟨fun g h => ?_, fun g a h => ?_, fun g h h' => ?_⟩
  · rw [lg_rowsRound v hn solve L own g g.2, if_neg h]
  · have h0 := rX_unassigned v hn solve L own a g h
    have hg : lg (labR (VM v) L own) g ≤ m := by rw [lg_labR v hn L own g g.2, if_pos h0]; exact hLle g
    rw [lg_rowsRound v hn solve L own g g.2, if_pos h0]
    exact (rowPick_spec v hn solve hS _ hR hone g hg).1 a h
  · have hg : lg (labR (VM v) L own) g ≤ m := by rw [lg_labR v hn L own g g.2, if_pos h]; exact hLle g
    rw [lg_rowsRound v hn solve L own g g.2, if_pos h]
    exact (rowPick_spec v hn solve hS _ hR hone g hg).2 h'

theorem rX_best {solve : Solver} (hS : SolveSpec solve) (L own : List ℕ) (hLle : ∀ g : Fin m, lg L g ≤ m)
    (hat : AtomR (m := m) L own) (hOneL : OneNN v L) :
    BestRow (Mo v) (Zs (m := m) (labR (VM v) L own)) (Ps (labR (VM v) L own))
      (rowQ n (Zs (m := m) (labR (VM v) L own)).card) (rX v solve L own) := by
  rw [← zsL_len v hn]
  exact row_best v hn hS _ (labR_one v hn L own hLle hat hOneL)

theorem rX_same (solve : Solver) (L own : List ℕ) (g g' : Fin m)
    (he : lg (labR (VM v) L own) g = lg (labR (VM v) L own) g') (h0 : lg (labR (VM v) L own) g ≠ 0) (a : Fin n) :
    g ∈ rX v solve L own a ↔ g' ∈ rX v solve L own a := by
  have key : ∀ x : Fin m, lg (labR (VM v) L own) x ≠ 0 → (x ∈ rX v solve L own a ↔
      (n ≤ (rowSol solve (VM v) (labR (VM v) L own)).getD (rC (VM v) (labR (VM v) L own) + a) 0 ∧
       (rowSol solve (VM v) (labR (VM v) L own)).getD (rC (VM v) (labR (VM v) L own) + a) 0 < n + m) ∧
      lg (labR (VM v) L own) x =
        (rowSol solve (VM v) (labR (VM v) L own)).getD (rC (VM v) (labR (VM v) L own) + a) 0 - n + 1) := by
    intro x hx
    simp only [rX, rowX, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨t, ht, e, -⟩ | h)
      · have := (zsL_get v hn _ t ht).2; rw [e] at this; exact absurd this hx
      · split at h
        · rename_i hc; rw [mem_blk] at h; exact ⟨hc, h⟩
        · simp at h
    · rintro ⟨hc, e⟩; right; split
      · rw [mem_blk]; exact e
      · rename_i hc'; exact absurd hc hc'
  rw [key g h0, key g' (he ▸ h0), he]

theorem own1_zero {solve : Solver} (hS : SolveSpec solve) (L own : List ℕ) (hLle : ∀ g : Fin m, lg L g ≤ m)
    (hat : AtomR (m := m) L own) (hOneL : OneNN v L) (g : Fin m) :
    lg (rowsRound solve (VM v) L own) g = 0 ↔ lg own g = 0 ∧ ∀ a, g ∉ rX v solve L own a := by
  obtain ⟨r1, r2, r3⟩ := round_char v hn hS L own hLle hat hOneL
  constructor
  · intro h
    by_cases h0 : lg own g = 0
    · refine ⟨h0, fun a ha => ?_⟩; rw [r2 g a ha] at h; omega
    · rw [r1 g h0] at h; exact absurd h h0
  · rintro ⟨h0, h1⟩; exact r3 g h0 h1

theorem atom_round {solve : Solver} (hS : SolveSpec solve) (L own : List ℕ) (hLle : ∀ g : Fin m, lg L g ≤ m)
    (hat : AtomR (m := m) L own) (hOneL : OneNN v L) : AtomR (m := m) L (rowsRound solve (VM v) L own) := by
  intro g g' he hb
  rw [own1_zero v hn hS L own hLle hat hOneL, own1_zero v hn hS L own hLle hat hOneL]
  by_cases h0 : lg own g = 0
  · have h0' := (hat g g' he hb).mp h0
    have hR : lg (labR (VM v) L own) g = lg (labR (VM v) L own) g' := by
      rw [lg_labR v hn L own g g.2, lg_labR v hn L own g' g'.2, if_pos h0, if_pos h0', he]
    have hR0 : lg (labR (VM v) L own) g ≠ 0 := by rw [lg_labR v hn L own g g.2, if_pos h0]; omega
    constructor
    · rintro ⟨-, h⟩; exact ⟨h0', fun a ha => h a ((rX_same v hn solve L own g g' hR hR0 a).mpr ha)⟩
    · rintro ⟨-, h⟩; exact ⟨h0, fun a ha => h a ((rX_same v hn solve L own g g' hR hR0 a).mp ha)⟩
  · have h0' : lg own g' ≠ 0 := fun e => h0 ((hat g g' he hb).mpr e)
    exact ⟨fun h => absurd h.1 h0, fun h => absurd h.1 h0'⟩

theorem left_eqs {solve : Solver} (hS : SolveSpec solve) (L own : List ℕ) (hLle : ∀ g : Fin m, lg L g ≤ m)
    (hat : AtomR (m := m) L own) (hOneL : OneNN v L) :
    Zs (m := m) (labR (VM v) L (rowsRound solve (VM v) L own)) =
      leftZ (Zs (labR (VM v) L own)) (rX v solve L own) ∧
    Ps (m := m) (labR (VM v) L (rowsRound solve (VM v) L own)) =
      leftP (Ps (labR (VM v) L own)) (rX v solve L own) := by
  have hz := own1_zero v hn hS L own hLle hat hOneL
  constructor
  · ext g
    simp only [leftZ, Finset.mem_filter, Zs, mem_blk, lg_labR v hn L _ g g.2]
    by_cases h1 : lg (rowsRound solve (VM v) L own) g = 0
    · rw [if_pos h1]; obtain ⟨h2, h3⟩ := (hz g).mp h1; rw [if_pos h2]; simp [h3]
    · rw [if_neg h1]
      simp only [show m + 1 ≠ 0 by omega, false_iff, not_and]
      intro h4 h5
      split at h4
      · exact h1 ((hz g).mpr ⟨by assumption, h5⟩)
      · omega
  · have hblk1 : ∀ b, 1 ≤ b → b ≤ m → blk (m := m) (labR (VM v) L (rowsRound solve (VM v) L own)) b =
        (blk (labR (VM v) L own) b).filter (fun g => ∀ a, g ∉ rX v solve L own a) := by
      intro b hb1 hb2
      rw [blk_labR v hn _ _ b hb2, blk_labR v hn _ _ b hb2]
      ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hz g]; tauto
    ext S
    simp only [leftP, Finset.mem_filter, mem_Ps]
    constructor
    · rintro ⟨b, hb, hne, rfl⟩
      obtain ⟨g, hg⟩ := hne
      rw [hblk1 b hb.1 hb.2] at hg ⊢
      obtain ⟨hgb, hgX⟩ := Finset.mem_filter.mp hg
      have hall : ∀ g' ∈ blk (m := m) (labR (VM v) L own) b, ∀ a, g' ∉ rX v solve L own a := by
        intro g' hg' a
        rw [mem_blk] at hgb hg'
        rw [← rX_same v hn solve L own g g' (hgb.trans hg'.symm) (by omega) a]
        exact hgX a
      have e : (blk (m := m) (labR (VM v) L own) b).filter (fun g => ∀ a, g ∉ rX v solve L own a) =
          blk (labR (VM v) L own) b := Finset.filter_true_of_mem hall
      rw [e]
      refine ⟨⟨b, hb, ⟨g, hgb⟩, rfl⟩, fun a => ?_⟩
      rw [Finset.disjoint_left]; intro x hx hxX; exact hall x hx a hxX
    · rintro ⟨⟨b, hb, hne, rfl⟩, hdis⟩
      have e : (blk (m := m) (labR (VM v) L own) b).filter (fun g => ∀ a, g ∉ rX v solve L own a) =
          blk (labR (VM v) L own) b :=
        Finset.filter_true_of_mem (fun g hg a hgX => Finset.disjoint_left.mp (hdis a) hg hgX)
      refine ⟨b, hb, ?_, ?_⟩
      · rw [hblk1 b hb.1 hb.2, e]; exact hne
      · rw [hblk1 b hb.1 hb.2, e]

theorem round_fix (solve : Solver) (L own : List ℕ) (hl : own.length = m) (h : ∀ g : Fin m, lg own g ≠ 0) :
    rowsRound solve (VM v) L own = own := by
  apply List.ext_getElem (by rw [len_rowsRound v hn, hl])
  intro g h1 h2
  have hg : g < m := by rwa [len_rowsRound v hn] at h1
  have e := lg_rowsRound v hn solve L own g hg
  rw [if_neg (h ⟨g, hg⟩)] at e
  unfold lg at e
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at e

theorem rows_loop {solve : Solver} (hS : SolveSpec solve) (L : List ℕ) (hLle : ∀ g : Fin m, lg L g ≤ m)
    (hLeg : Legal (Mo v) (Zs (m := m) L) (Ps L)) (hOneL : OneNN v L) :
    ∀ k (own : List ℕ), own.length = m → AtomR (m := m) L own →
      (n ≤ (Zs (m := m) (labR (VM v) L own)).card ∨ Ps (m := m) (labR (VM v) L own) = ∅) →
      (Zs (m := m) (labR (VM v) L own)).card < k →
      let own' := (rowsRound solve (VM v) L)^[k] own
      own'.length = m ∧ (∀ g : Fin m, lg own g ≠ 0 → lg own' g = lg own g) ∧ (∀ g : Fin m, lg own' g ≠ 0) ∧
        RowsOK (Mo v) (Zs (m := m) (labR (VM v) L own)) (Ps (labR (VM v) L own)) (newB (n := n) own own') := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  intro k
  induction k with
  | zero => intro own _ _ _ hk; omega
  | succ k ih =>
    intro own hl hat hlarge hk
    obtain ⟨r1, r2, r3⟩ := round_char v hn hS L own hLle hat hOneL
    have hbest := rX_best v hn hS L own hLle hat hOneL
    have hleg := labR_legal v hn L own hLle hat hLeg
    obtain ⟨-, -, -, hreg, -⟩ := labR_facts v hn L own hLle hat
    set own1 := rowsRound solve (VM v) L own with hown1
    have hl1 : own1.length = m := len_rowsRound v hn solve L own
    have hat1 := atom_round v hn hS L own hLle hat hOneL
    obtain ⟨hZ1, hP1⟩ := left_eqs v hn hS L own hLle hat hOneL
    set X := rX v solve L own with hX
    have hXun := rX_unassigned v hn solve L own
    by_cases hsmall : (Zs (m := m) (labR (VM v) L own)).card ≤ n
    · have hq : rowQ n (Zs (m := m) (labR (VM v) L own)).card = (Zs (m := m) (labR (VM v) L own)).card := by
        unfold rowQ; rw [if_pos hsmall]
      rw [hq] at hbest
      have hok := rowsLast hleg (by simpa using hlarge) (by simpa using hsmall) hbest
      have hall : ∀ g : Fin m, lg own1 g ≠ 0 := by
        intro g
        by_cases h0 : lg own g = 0
        · obtain ⟨a, ha⟩ := hok.1.2.2 g (hreg g h0)
          rw [r2 g a ha]; omega
        · rw [r1 g h0]; exact h0
      have hfix := round_fix v hn solve L own1 hl1 hall
      show _ ∧ _
      rw [Function.iterate_succ_apply, Function.iterate_fixed hfix]
      refine ⟨hl1, fun g h => r1 g h, hall, ?_⟩
      convert hok using 1
      funext a; ext g
      simp only [newB, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h0, h1⟩
        by_contra hx
        by_cases hex : ∃ a', g ∈ X a'
        · obtain ⟨a', ha'⟩ := hex
          rw [r2 g a' ha'] at h1
          have : a = a' := Fin.ext (by omega)
          subst this; exact hx ha'
        · push Not at hex; rw [r3 g h0 hex] at h1; omega
      · intro hx; exact ⟨hXun a g hx, r2 g a hx⟩
    · have hlarge' : n ≤ (Zs (m := m) (labR (VM v) L own)).card := by omega
      obtain ⟨-, hlz, -⟩ := rowsLeft hleg (by simpa using hsmall) (by simpa using hbest)
      have hqf := rowQ_facts n (Zs (m := m) (labR (VM v) L own)).card hn hsmall
      have hcard := rowCard hbest.1 hleg.1
      have hk1 : (Zs (m := m) (labR (VM v) L own1)).card < k := by rw [hZ1, hcard]; omega
      obtain ⟨l', k1, k2, hok'⟩ := ih own1 hl1 hat1 (Or.inl (by rw [hZ1]; simpa using hlz)) hk1
      rw [hZ1, hP1] at hok'
      have hok := rowsStep hleg (by simpa using hsmall) (by simpa using hbest) hok'
      show _ ∧ _
      rw [Function.iterate_succ_apply]
      refine ⟨l', fun g h => by rw [k1 g (by rw [r1 g h]; exact h), r1 g h], k2, ?_⟩
      convert hok using 1
      funext a; ext g
      simp only [newB, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨h0, h1⟩
        by_cases hex : ∃ a', g ∈ X a'
        · obtain ⟨a', ha'⟩ := hex
          have e1 := r2 g a' ha'
          rw [k1 g (by rw [e1]; omega), e1] at h1
          have : a = a' := Fin.ext (by omega)
          subst this; left; exact ha'
        · push Not at hex
          right; exact ⟨r3 g h0 hex, h1⟩
      · rintro (hx | ⟨hz, hy⟩)
        · have e1 := r2 g a hx
          exact ⟨hXun a g hx, by rw [k1 g (by rw [e1]; omega), e1]⟩
        · refine ⟨?_, hy⟩
          by_contra hne; rw [r1 g hne] at hz; exact hne hz

end

end MixedEFM.PolyAlg


-- ===== LocalSearch =====

open MixedEFM MixedEFM.Alg Finset

namespace MixedEFM.PolyAlg

def nnSum (V : Mat) (lab : List ℕ) (i : ℕ) : ℚ := ((nnL V lab i).map (uL V lab i)).sum

def pairsL (V : Mat) : List (ℕ × ℕ) := (List.range (mI V)).flatMap (fun c => (List.range (nA V)).map (fun i => (c, i)))

def legV (V : Mat) (lab : List ℕ) : List (ℕ × ℕ) :=
  (pairsL V).filter (fun p => decide (lg lab p.1 = 0) && decide (0 ≤ val V p.2 p.1 + nnSum V lab p.2))

def gmV (V : Mat) (lab : List ℕ) : List (ℕ × ℕ) :=
  (pairsL V).filter (fun p => decide (0 < lg lab p.1) && decide (0 ≤ val V p.2 p.1) &&
    decide (0 < uL V lab p.2 (lg lab p.1) - val V p.2 p.1))

def fresh (V : Mat) (lab : List ℕ) : ℕ := ((labs V).filter (fun b => decide (cL V lab b = 0))).headD 0

def mergeAt (V : Mat) (lab : List ℕ) (c i : ℕ) : List ℕ :=
  (List.range (mI V)).map (fun g =>
    if g = c ∨ (0 < lg lab g ∧ 0 ≤ uL V lab i (lg lab g)) then fresh V lab else lg lab g)

def lsStep (V : Mat) (lab : List ℕ) : List ℕ :=
  if (legV V lab).isEmpty then
    (if (gmV V lab).isEmpty then lab else setAt lab (mI V) ((gmV V lab).headD (0, 0)).1 (fresh V lab))
  else mergeAt V lab ((legV V lab).headD (0, 0)).1 ((legV V lab).headD (0, 0)).2

def labF (V : Mat) : List ℕ := (lsStep V)^[(mI V + 1) * (mI V + 1)] (lab3 V)

section
variable {n m : ℕ} (v : Fin n → Fin m → ℚ) (hn : 0 < n)
include hn

theorem mem_pairsL (c i : ℕ) : (c, i) ∈ pairsL (VM v) ↔ c < m ∧ i < n := by
  simp [pairsL, mI_VM v hn, nA_VM]

theorem mem_legV (lab : List ℕ) (c i : ℕ) :
    (c, i) ∈ legV (VM v) lab ↔ c < m ∧ i < n ∧ lg lab c = 0 ∧ 0 ≤ val (VM v) i c + nnSum (VM v) lab i := by
  simp only [legV, List.mem_filter, mem_pairsL v hn, Bool.and_eq_true, decide_eq_true_eq]; tauto

theorem mem_gmV (lab : List ℕ) (g i : ℕ) :
    (g, i) ∈ gmV (VM v) lab ↔ g < m ∧ i < n ∧ 0 < lg lab g ∧ 0 ≤ val (VM v) i g ∧
      0 < uL (VM v) lab i (lg lab g) - val (VM v) i g := by
  simp only [gmV, List.mem_filter, mem_pairsL v hn, Bool.and_eq_true, decide_eq_true_eq]; tauto

theorem nnSum_eq (lab : List ℕ) (i : Fin n) :
    nnSum (VM v) lab i = ∑ b ∈ (nnL (VM v) lab i).toFinset, uL (VM v) lab i b := by
  rw [nnSum, List.sum_toFinset _ (nodup_nnL v hn lab i)]

/-- legality from the absence of violations (no one-block hypothesis needed) -/
theorem legal_of2 (lab : List ℕ) (hI : Inv1 v lab) (hno : legV (VM v) lab = []) :
    Legal (Mo v) (Zs lab) (Ps lab) := by
  have hplain := plain_Ps (m := m) lab
  refine ⟨hplain, ?_, ?_⟩
  · intro S hS
    rw [mem_Ps] at hS
    obtain ⟨b, hb, hne, rfl⟩ := hS
    obtain ⟨i, hi⟩ := hI.2.2 b (by omega) hne
    exact ⟨hne, i, by simp only [Model.utility, Mo]; exact_mod_cast hi⟩
  · rintro T ⟨c, hc, U, hU, rfl⟩ i
    have hcZ : lg lab c = 0 := by simpa [Zs, blk] using hc
    have hnot : c ∉ U.biUnion id := by
      intro h
      obtain ⟨S, hS, hcS⟩ := Finset.mem_biUnion.mp h
      exact hplain.2 c hc S (hU hS) hcS
    have hdisj : Set.PairwiseDisjoint (U : Set (Finset (Fin m))) id := by
      intro S hS T hT ne
      exact Finset.disjoint_left.mpr fun g h1 h2 => ne (hplain.1 g S (hU hS) h1 T (hU hT) h2)
    let f : Finset (Fin m) → ℚ := fun S => ∑ g ∈ S, v i g
    have hT : (Mo v).utility i (insert c (U.biUnion id)) = ((v i c + ∑ S ∈ U, f S : ℚ) : ℝ) := by
      simp only [Model.utility, Mo]
      rw [Finset.sum_insert hnot, Finset.sum_biUnion hdisj]; simp [f]
    rw [hT]
    have hsplit : ∑ S ∈ U, f S ≤ ∑ S ∈ U.filter (fun S => 0 ≤ f S), f S := by
      rw [← Finset.sum_filter_add_sum_filter_not U (fun S => 0 ≤ f S)]
      have : ∑ S ∈ U.filter (fun S => ¬ 0 ≤ f S), f S ≤ 0 :=
        Finset.sum_nonpos fun S hS => (le_of_lt (not_le.mp (Finset.mem_filter.mp hS).2))
      linarith
    -- labels of the non-negative blocks
    have hlab : ∀ S ∈ U, ∃ b, (1 ≤ b ∧ b ≤ m) ∧ (blk (m := m) lab b).Nonempty ∧ S = blk lab b := by
      intro S hS; obtain ⟨b, hb, hne, rfl⟩ := (mem_Ps lab S).mp (hU hS); exact ⟨b, hb, hne, rfl⟩
    have hle : ∑ S ∈ U.filter (fun S => 0 ≤ f S), f S ≤ nnSum (VM v) lab i := by
      rw [nnSum_eq v hn]
      set B' := (nnL (VM v) lab i).toFinset.filter (fun b => blk (m := m) lab b ∈ U ∧ 0 ≤ f (blk lab b))
      have himage : U.filter (fun S => 0 ≤ f S) = B'.image (blk lab) := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_image, B', List.mem_toFinset]
        constructor
        · rintro ⟨hSU, hf⟩
          obtain ⟨b, hb, hne, rfl⟩ := (mem_Ps lab S).mp (hU hSU)
          exact ⟨b, ⟨(mem_nnL v hn lab i b).mpr ⟨hb, hne, hf⟩, hSU, hf⟩, rfl⟩
        · rintro ⟨b, ⟨-, hSU, hf⟩, rfl⟩; exact ⟨hSU, hf⟩
      have hinj : Set.InjOn (blk (m := m) lab) B' := by
        intro b hb b' _ heq
        simp only [B', Finset.coe_filter, Set.mem_ofPred_eq, List.mem_toFinset] at hb
        obtain ⟨g, hg⟩ := ((mem_nnL v hn lab i b).mp hb.1).2.1
        have hg' : g ∈ blk (m := m) lab b' := heq ▸ hg
        rw [mem_blk] at hg hg'; omega
      rw [himage, Finset.sum_image hinj]
      calc ∑ b ∈ B', f (blk lab b) = ∑ b ∈ B', uL (VM v) lab i b :=
            Finset.sum_congr rfl fun b _ => (uL_VM v hn lab i b).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun b hb _ => by
            rw [List.mem_toFinset] at hb
            rw [uL_VM v hn]; exact ((mem_nnL v hn lab i b).mp hb).2.2
    have hv : (0 : ℚ) > v i c + nnSum (VM v) lab i := by
      by_contra hge; push Not at hge
      have := (mem_legV v hn lab c i).mpr ⟨c.2, i.2, hcZ, by rw [val_VM]; exact hge⟩
      rw [hno] at this; simp at this
    have : v i c + ∑ S ∈ U, f S < 0 := by linarith
    exact_mod_cast this

def NZ (lab : List ℕ) : ℕ := (Finset.univ.filter (fun g : Fin m => lg lab g ≠ 0)).card

omit hn in
theorem lg_rmap (f : ℕ → ℕ) (g : ℕ) (hg : g < m) : lg ((List.range m).map f) g = f g := by
  simp [lg, List.getD_eq_getElem?_getD, hg]

omit hn in
theorem sum_blk_le (lab : List ℕ) : ∑ b ∈ Finset.Icc 1 m, (blk (m := m) lab b).card ≤ NZ (m := m) lab := by
  rw [← Finset.card_biUnion]
  · apply Finset.card_le_card
    intro g hg
    simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_blk] at hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · intro a _ b _ hab
    exact Finset.disjoint_left.mpr fun g h1 h2 => hab (by rw [mem_blk] at h1 h2; omega)

omit hn in
theorem exists_empty (lab : List ℕ)
    (h : NZ (m := m) lab < m ∨ ∃ g h : Fin m, g ≠ h ∧ lg lab g = lg lab h ∧ 0 < lg lab g ∧ lg lab g ≤ m) :
    ∃ b, (1 ≤ b ∧ b ≤ m) ∧ blk (m := m) lab b = ∅ := by
  by_contra hno
  push Not at hno
  have hne : ∀ b ∈ Finset.Icc 1 m, 1 ≤ (blk (m := m) lab b).card := fun b hb => by
    rw [Finset.mem_Icc] at hb
    exact Finset.card_pos.mpr (hno b hb)
  have hs := sum_blk_le (m := m) lab
  have hnz : NZ (m := m) lab ≤ m := (Finset.card_le_univ _).trans (by simp)
  have h1 : ∑ b ∈ Finset.Icc 1 m, (1 : ℕ) = m := by simp
  rcases h with h | ⟨g, h', hgh, heq, hpos, hle⟩
  · have := Finset.sum_le_sum hne; omega
  · have hlt : ∑ b ∈ Finset.Icc 1 m, (1 : ℕ) < ∑ b ∈ Finset.Icc 1 m, (blk (m := m) lab b).card := by
      apply Finset.sum_lt_sum hne
      refine ⟨lg lab g, Finset.mem_Icc.mpr ⟨hpos, hle⟩, ?_⟩
      have : ({g, h'} : Finset (Fin m)) ⊆ blk lab (lg lab g) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> rw [mem_blk]; exact heq.symm
      have := Finset.card_le_card this
      rw [Finset.card_pair hgh] at this; omega
    omega

theorem fresh_spec (lab : List ℕ) (h : ∃ b, (1 ≤ b ∧ b ≤ m) ∧ blk (m := m) lab b = ∅) :
    (1 ≤ fresh (VM v) lab ∧ fresh (VM v) lab ≤ m) ∧ blk (m := m) lab (fresh (VM v) lab) = ∅ := by
  obtain ⟨b, hb, he⟩ := h
  have hmem : b ∈ (labs (VM v)).filter (fun b => decide (cL (VM v) lab b = 0)) := by
    rw [List.mem_filter, mem_labs v hn, decide_eq_true_eq, cL_VM v hn, he]; exact ⟨hb, rfl⟩
  have hf : fresh (VM v) lab ∈ (labs (VM v)).filter (fun b => decide (cL (VM v) lab b = 0)) := by
    unfold fresh
    cases hl : (labs (VM v)).filter (fun b => decide (cL (VM v) lab b = 0)) with
    | nil => rw [hl] at hmem; simp at hmem
    | cons x t => simp
  rw [List.mem_filter, mem_labs v hn, decide_eq_true_eq, cL_VM v hn, Finset.card_eq_zero] at hf
  exact hf

omit hn in
theorem headD_mem {α : Type} {l : List α} (h : l ≠ []) (d : α) : l.headD d ∈ l := by
  cases l with
  | nil => exact absurd rfl h
  | cons x t => simp

/-! ### the merge step -/

theorem lg_merge (lab : List ℕ) (c i : ℕ) (g : Fin m) :
    lg (mergeAt (VM v) lab c i) g =
      if (g : ℕ) = c ∨ (0 < lg lab g ∧ 0 ≤ uL (VM v) lab i (lg lab g)) then fresh (VM v) lab else lg lab g := by
  rw [mergeAt, mI_VM v hn, lg_rmap _ _ g.2]

theorem merge_facts (lab : List ℕ) (hI : Inv1 v lab) (c : Fin m) (i : Fin n) (hc : lg lab c = 0)
    (hv : 0 ≤ val (VM v) i c + nnSum (VM v) lab i) :
    Inv1 v (mergeAt (VM v) lab c i) ∧ NZ (m := m) lab + 1 ≤ NZ (m := m) (mergeAt (VM v) lab c i) ∧
      1 ≤ Mu1 (m := m) (mergeAt (VM v) lab c i) ∧
      Zs (m := m) (mergeAt (VM v) lab c i) ⊆ Zs lab := by
  set L' := mergeAt (VM v) lab c i with hL'
  have hnz : NZ (m := m) lab < m := by
    unfold NZ
    refine (Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => ?_⟩).trans_eq (by simp)
    have := h (Finset.mem_univ c); simp [hc] at this
  obtain ⟨hF, hFe⟩ := fresh_spec v hn lab (exists_empty lab (Or.inl hnz))
  set F := fresh (VM v) lab
  have hlg : ∀ g : Fin m, lg L' g =
      if (g : ℕ) = c ∨ (0 < lg lab g ∧ 0 ≤ uL (VM v) lab i (lg lab g)) then F else lg lab g :=
    lg_merge v hn lab c i
  have hnotF : ∀ g : Fin m, lg lab g ≠ F := fun g h => by
    have : g ∈ blk (m := m) lab F := by rw [mem_blk]; exact h
    rw [hFe] at this; simp at this
  have hzero : ∀ g : Fin m, lg L' g = 0 → lg lab g = 0 := by
    intro g h; rw [hlg] at h; split at h
    · omega
    · exact h
  -- the fresh block
  have hblkF : blk (m := m) L' F = insert c ((nnL (VM v) lab i).toFinset.biUnion (blk lab)) := by
    ext g
    rw [mem_blk, hlg, Finset.mem_insert, Finset.mem_biUnion]
    simp only [List.mem_toFinset, mem_blk]
    constructor
    · intro h
      split at h
      · next hcond =>
        rcases hcond with h1 | ⟨h1, h2⟩
        · left; exact Fin.ext h1
        · right; refine ⟨lg lab g, ?_, rfl⟩
          rw [mem_nnL v hn]
          refine ⟨⟨h1, hI.1.2 g⟩, ⟨g, by rw [mem_blk]⟩, ?_⟩
          rw [← uL_VM v hn]; exact h2
      · exact absurd h (hnotF g)
    · rintro (rfl | ⟨b, hb, hgb⟩)
      · rw [if_pos (Or.inl rfl)]
      · rw [if_pos]
        right; rw [hgb]
        obtain ⟨hb1, -, hb3⟩ := (mem_nnL v hn lab i b).mp hb
        exact ⟨by omega, by rw [uL_VM v hn]; exact hb3⟩
  have hblkO : ∀ b, b ≠ F → 0 < b → (blk (m := m) L' b).Nonempty → blk (m := m) L' b = blk lab b := by
    intro b hbF hb ⟨g0, hg0⟩
    rw [mem_blk, hlg] at hg0
    split at hg0
    · exact absurd hg0.symm hbF
    · next hcond =>
      push Not at hcond
      have hneg : uL (VM v) lab i b < 0 := by
        rw [← hg0]; exact hcond.2 (by omega)
      ext h
      rw [mem_blk, mem_blk, hlg]
      split
      · next hc2 =>
        constructor
        · intro e; exact absurd e.symm hbF
        · intro e
          rcases hc2 with h1 | ⟨_, h2⟩
          · have : lg lab h = 0 := by rw [show h = c from Fin.ext h1]; exact hc
            omega
          · rw [e] at h2; linarith
      · exact Iff.rfl
  refine ⟨⟨⟨by simp [L', mergeAt, mI_VM v hn], fun g => ?_⟩, fun g hg => hI.2.1 g (hzero g hg), ?_⟩,
    ?_, ?_, ?_⟩
  · rw [hlg]; split
    · exact hF.2
    · exact hI.1.2 g
  · intro b hb hne
    by_cases hbF : b = F
    · refine ⟨i, ?_⟩
      subst hbF
      rw [hblkF, Finset.sum_insert, Finset.sum_biUnion]
      · rw [val_VM, nnSum_eq v hn] at hv
        simp only [← uL_VM v hn]; linarith
      · intro a _ b _ hab
        exact Finset.disjoint_left.mpr fun g h1 h2 => hab (by rw [mem_blk] at h1 h2; omega)
      · simp only [Finset.mem_biUnion, List.mem_toFinset, mem_blk, not_exists, not_and]
        intro b hb e
        have := ((mem_nnL v hn lab i b).mp hb).1.1; omega
    · have e := hblkO b hbF hb hne
      rw [e] at hne ⊢
      exact hI.2.2 b hb hne
  · unfold NZ
    have hsub : insert c (Finset.univ.filter (fun g : Fin m => lg lab g ≠ 0)) ⊆
        Finset.univ.filter (fun g : Fin m => lg L' g ≠ 0) := by
      intro g hg
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      intro h0
      rcases hg with rfl | hg
      · rw [hlg, if_pos (Or.inl rfl)] at h0; omega
      · exact hg (hzero g h0)
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hc])] at this
    exact this
  · unfold Mu1
    apply Finset.card_pos.mpr
    refine ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hF, c, ?_⟩⟩
    rw [hblkF]; exact Finset.mem_insert_self _ _
  · intro g hg
    unfold Zs at hg ⊢
    rw [mem_blk] at hg ⊢
    exact hzero g hg

/-! ### the split step -/

theorem split_facts (lab : List ℕ) (hI : Inv1 v lab) (g : Fin m) (i : Fin n) (hpos : 0 < lg lab g)
    (hvg : 0 ≤ val (VM v) i g) (hgt : 0 < uL (VM v) lab i (lg lab g) - val (VM v) i g) :
    Inv1 v (setAt lab (mI (VM v)) g (fresh (VM v) lab)) ∧
      NZ (m := m) (setAt lab (mI (VM v)) g (fresh (VM v) lab)) = NZ (m := m) lab ∧
      Mu1 (m := m) lab < Mu1 (m := m) (setAt lab (mI (VM v)) g (fresh (VM v) lab)) ∧
      Zs (m := m) (setAt lab (mI (VM v)) g (fresh (VM v) lab)) ⊆ Zs lab := by
  set b := lg lab g with hb
  rw [val_VM, uL_VM v hn] at *
  have herase : 0 < ∑ x ∈ (blk (m := m) lab b).erase g, v i x := by
    rw [Finset.sum_erase_eq_sub (by rw [mem_blk])]; exact hgt
  obtain ⟨h0, hh0⟩ := Finset.nonempty_of_sum_ne_zero herase.ne'
  have hh0' := Finset.mem_erase.mp hh0
  have hb' : lg lab h0 = b := (mem_blk _ _ _).mp hh0'.2
  obtain ⟨hF, hFe⟩ := fresh_spec v hn lab (exists_empty lab (Or.inr ⟨g, h0, Ne.symm hh0'.1, hb'.symm, hpos, hI.1.2 g⟩))
  set F := fresh (VM v) lab
  set L' := setAt lab (mI (VM v)) g F
  have hlg : ∀ x : Fin m, lg L' x = if x = g then F else lg lab x := by
    intro x
    rw [lg_setAt _ _ _ _ _ (by rw [mI_VM v hn]; exact x.2)]
    simp only [Fin.val_inj]
  have hnotF : ∀ x : Fin m, lg lab x ≠ F := fun x h => by
    have : x ∈ blk (m := m) lab F := by rw [mem_blk]; exact h
    rw [hFe] at this; simp at this
  have hblkF : blk (m := m) L' F = {g} := by
    ext x; rw [mem_blk, hlg, Finset.mem_singleton]
    split
    · simp_all
    · next hx => exact ⟨fun h => absurd h (hnotF x), fun h => absurd h hx⟩
  have hblkO : ∀ b', b' ≠ F → blk (m := m) L' b' = (blk lab b').erase g := by
    intro b' hb'F
    ext x; rw [mem_blk, hlg, Finset.mem_erase, mem_blk]
    split
    · next hx => exact ⟨fun h => absurd h.symm hb'F, fun h => absurd hx h.1⟩
    · next hx => exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩
  refine ⟨⟨⟨by simp [L', len_setAt, mI_VM v hn], fun x => ?_⟩, fun x hx => ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hlg]; split
    · exact hF.2
    · exact hI.1.2 x
  · rw [hlg] at hx; split at hx
    · omega
    · exact hI.2.1 x hx
  · intro b' hb'0 hne
    by_cases hb'F : b' = F
    · subst hb'F; rw [hblkF]; exact ⟨i, by simpa [val_VM] using hvg⟩
    · rw [hblkO b' hb'F] at hne ⊢
      by_cases hbb : b' = b
      · subst hbb; exact ⟨i, herase.le⟩
      · have hg' : g ∉ blk (m := m) lab b' := by rw [mem_blk]; exact fun h => hbb (by rw [← h])
        rw [Finset.erase_eq_of_notMem hg'] at hne ⊢
        exact hI.2.2 b' hb'0 hne
  · unfold NZ; congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hlg]
    split
    · next hx => subst hx; omega
    · exact Iff.rfl
  · unfold Mu1
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff]
    refine ⟨F, ?_, ?_⟩
    · simp [hFe]
    · intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hF, by rw [hblkF]; simp⟩
      · obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
        have hxF : x ≠ F := fun e => by rw [e, hFe] at hx2; simp at hx2
        refine Finset.mem_filter.mpr ⟨hx1, ?_⟩
        rw [hblkO x hxF]
        by_cases hxb : x = b
        · subst hxb; exact ⟨h0, hh0⟩
        · have hg' : g ∉ blk (m := m) lab x := by rw [mem_blk]; exact fun h => hxb (by rw [← h])
          rw [Finset.erase_eq_of_notMem hg']; exact hx2
  · unfold Zs; rw [hblkO 0 (by omega)]; exact Finset.erase_subset _ _

/-! ### the local search loop -/

def Wt (lab : List ℕ) : ℕ := (m + 1) * NZ (m := m) lab + Mu1 (m := m) lab

theorem ls_step (lab : List ℕ) (hI : Inv1 v lab)
    (hnd : ¬ (legV (VM v) lab = [] ∧ gmV (VM v) lab = [])) :
    Inv1 v (lsStep (VM v) lab) ∧ Wt (m := m) lab < Wt (m := m) (lsStep (VM v) lab) ∧
      Zs (m := m) (lsStep (VM v) lab) ⊆ Zs lab := by
  have hmu := mu1_le (m := m) hn lab
  by_cases h1 : legV (VM v) lab = []
  · have h2 : gmV (VM v) lab ≠ [] := fun h => hnd ⟨h1, h⟩
    have hmem := headD_mem h2 (0, 0)
    set p := (gmV (VM v) lab).headD (0, 0) with hp
    obtain ⟨hg, hi, hpos, hvg, hgt⟩ := (mem_gmV v hn lab p.1 p.2).mp hmem
    have hst : lsStep (VM v) lab = setAt lab (mI (VM v)) (⟨p.1, hg⟩ : Fin m) (fresh (VM v) lab) := by
      simp only [lsStep, h1, List.isEmpty_nil, if_true]
      rw [if_neg (by simpa using h2)]
    rw [hst]
    obtain ⟨a, b, c, d⟩ := split_facts v hn lab hI ⟨p.1, hg⟩ ⟨p.2, hi⟩ hpos hvg hgt
    refine ⟨a, ?_, d⟩
    unfold Wt; rw [b]; omega
  · have hmem := headD_mem h1 (0, 0)
    set p := (legV (VM v) lab).headD (0, 0) with hp
    obtain ⟨hc, hi, hz, hv⟩ := (mem_legV v hn lab p.1 p.2).mp hmem
    have hst : lsStep (VM v) lab = mergeAt (VM v) lab (⟨p.1, hc⟩ : Fin m) (⟨p.2, hi⟩ : Fin n) := by
      simp only [lsStep]
      rw [if_neg (by simpa using h1)]
    rw [hst]
    obtain ⟨a, b, c, d⟩ := merge_facts v hn lab hI ⟨p.1, hc⟩ ⟨p.2, hi⟩ hz hv
    refine ⟨a, ?_, d⟩
    unfold Wt
    have := Nat.mul_le_mul_left (m + 1) b
    rw [Nat.mul_add] at this
    omega

theorem ls_fix (lab : List ℕ) (h : legV (VM v) lab = [] ∧ gmV (VM v) lab = []) :
    lsStep (VM v) lab = lab := by
  simp [lsStep, h.1, h.2]

theorem wt_lt (lab : List ℕ) : Wt (m := m) lab < (m + 1) * (m + 1) := by
  have h1 : NZ (m := m) lab ≤ m := (Finset.card_le_univ _).trans (by simp)
  have h2 := mu1_le (m := m) hn lab
  have := Nat.mul_le_mul_left (m + 1) h1
  unfold Wt
  have e : (m + 1) * (m + 1) = (m + 1) * m + m + 1 := by ring
  omega

theorem labF_spec :
    Inv1 v (labF (VM v)) ∧ Zs (m := m) (labF (VM v)) ⊆ Zs (lab3 (VM v)) ∧
      legV (VM v) (labF (VM v)) = [] ∧ gmV (VM v) (labF (VM v)) = [] := by
  have := iter_done (lsStep (VM v)) (fun lab => Inv1 v lab ∧ Zs (m := m) lab ⊆ Zs (lab3 (VM v)))
    (fun lab => legV (VM v) lab = [] ∧ gmV (VM v) lab = [])
    (fun lab => (m + 1) * (m + 1) - Wt (m := m) lab)
    (fun x hx => by
      by_cases h : legV (VM v) x = [] ∧ gmV (VM v) x = []
      · rw [ls_fix v hn x h]; exact hx
      · obtain ⟨a, -, c⟩ := ls_step v hn x hx.1 h
        exact ⟨a, c.trans hx.2⟩)
    (fun x _ h => ls_fix v hn x h)
    (fun x hx h => by
      have := (ls_step v hn x hx.1 h).2.1
      have := wt_lt (m := m) hn x
      omega)
    ((m + 1) * (m + 1)) (lab3 (VM v)) ⟨(lab3_spec v hn).1, subset_rfl⟩ (Nat.sub_le _ _)
  rw [labF, mI_VM v hn]
  exact ⟨this.1.1, this.1.2, this.2.1, this.2.2⟩

theorem labF_legal : Legal (Mo v) (Zs (m := m) (labF (VM v))) (Ps (labF (VM v))) :=
  legal_of2 v hn _ (labF_spec v hn).1 (labF_spec v hn).2.2.1

theorem labF_min : ∀ S ∈ Ps (m := m) (labF (VM v)), Bundles.GoodMinimal (Mo v) S := by
  intro S hS
  obtain ⟨hI, -, -, hgm⟩ := labF_spec v hn
  obtain ⟨b, hb, hne, rfl⟩ := (mem_Ps _ S).mp hS
  refine ⟨(labF_legal v hn).2.1 _ hS, fun i g hg hv => ?_⟩
  have hvq : 0 ≤ v i g := by simpa [Mo] using hv
  rw [mem_blk] at hg
  have hnot : (g.1, i.1) ∉ gmV (VM v) (labF (VM v)) := by rw [hgm]; simp
  rw [mem_gmV v hn] at hnot
  push Not at hnot
  have := hnot g.2 i.2 (by omega) (by rw [val_VM]; exact hvq)
  rw [val_VM, uL_VM v hn, hg] at this
  simp only [Model.utility, Mo]
  rw [Finset.sum_erase_eq_sub (by rw [mem_blk]; exact hg)]
  have : ((∑ x ∈ blk (labF (VM v)) b, v i x - v i g : ℚ) : ℝ) ≤ 0 := by exact_mod_cast (by linarith)
  push_cast at this; exact this

end

end MixedEFM.PolyAlg


-- ===== Alg7 =====

open MixedEFM MixedEFM.Alg Finset

namespace MixedEFM.PolyAlg

/-! ## Algorithm 7 (expansion), computational side

State `asg : List ℕ` over items: `0` = residual, `q+1` = attached to chore `q`. -/

def wQ (V : Mat) (lab asg : List ℕ) (a q : ℕ) : ℚ :=
  val V a ((zsL V lab).getD q 0) +
    ((List.range (mI V)).map (fun g => if 0 < lg lab g ∧ lg asg g = q + 1 then val V a g else 0)).sum

def resid (V : Mat) (lab asg : List ℕ) : List ℕ :=
  (labs V).filter (fun b => decide (0 < cL V lab b) &&
    (List.range (mI V)).all (fun g => decide (lg lab g ≠ b) || decide (lg asg g = 0)))

def rp (V : Mat) (lab asg : List ℕ) (a : ℕ) : List ℕ :=
  (resid V lab asg).filter (fun b => decide (0 ≤ uL V lab a b))

def rv (V : Mat) (lab asg : List ℕ) (a : ℕ) : ℚ := ((rp V lab asg a).map (uL V lab a)).sum

def fSol (solve : Solver) (V : Mat) (lab asg : List ℕ) (q a : ℕ) : List ℕ :=
  solve (gmat (nA V) (forcedEnt (zsL V lab).length (fun c r => wQ V lab asg c r) q a))

def fScore (solve : Solver) (V : Mat) (lab asg : List ℕ) (q a : ℕ) : ℚ :=
  ((List.range (zsL V lab).length).map
    (fun r => wQ V lab asg ((fSol solve V lab asg q a).getD r 0) r)).sum + rv V lab asg a

def prs (V : Mat) (lab : List ℕ) : List (ℕ × ℕ) :=
  (List.range (zsL V lab).length).flatMap (fun q => (List.range (nA V)).map (fun a => (q, a)))

def lexLe (x y : ℚ × ℕ) : Bool := decide (x.1 < y.1) || (decide (x.1 = y.1) && decide (x.2 ≤ y.2))

def keyF (solve : Solver) (V : Mat) (lab asg : List ℕ) (p : ℕ × ℕ) : ℚ × ℕ :=
  (fScore solve V lab asg p.1 p.2, (rp V lab asg p.2).length)

def best (solve : Solver) (V : Mat) (lab asg : List ℕ) : ℕ × ℕ :=
  ((prs V lab).filter (fun p => (prs V lab).all
    (fun p' => lexLe (keyF solve V lab asg p') (keyF solve V lab asg p)))).headD (0, 0)

def a7Step (solve : Solver) (V : Mat) (lab asg : List ℕ) : List ℕ :=
  (List.range (mI V)).map (fun g =>
    if lg asg g = 0 ∧ lg lab g ∈ rp V lab asg (best solve V lab asg).2 then (best solve V lab asg).1 + 1
    else lg asg g)

def asg0 (V : Mat) : List ℕ := (List.range (mI V)).map (fun _ => 0)

def a7Loop (solve : Solver) (V : Mat) (lab : List ℕ) : List ℕ := (a7Step solve V lab)^[mI V] (asg0 V)

theorem lexLe_iff (x y : ℚ × ℕ) : lexLe x y = true ↔ x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 ≤ y.2) := by
  simp [lexLe]

theorem exists_lexmax {α : Type} (key : α → ℚ × ℕ) (l : List α) (hl : l ≠ []) :
    ∃ p ∈ l, ∀ p' ∈ l, lexLe (key p') (key p) = true := by
  induction l with
  | nil => exact absurd rfl hl
  | cons x t ih =>
    by_cases ht : t = []
    · subst ht; refine ⟨x, by simp, fun p' hp' => ?_⟩
      simp only [List.mem_singleton] at hp'; subst hp'; rw [lexLe_iff]; right; exact ⟨rfl, le_rfl⟩
    obtain ⟨p, hp, hmax⟩ := ih ht
    by_cases hx : lexLe (key x) (key p) = true
    · refine ⟨p, List.mem_cons_of_mem _ hp, fun p' hp' => ?_⟩
      rcases List.mem_cons.mp hp' with rfl | h
      · exact hx
      · exact hmax p' h
    · refine ⟨x, List.mem_cons_self, fun p' hp' => ?_⟩
      rw [lexLe_iff] at hx; push Not at hx
      rw [lexLe_iff]
      rcases List.mem_cons.mp hp' with rfl | h
      · right; exact ⟨rfl, le_rfl⟩
      · have := (lexLe_iff _ _).mp (hmax p' h)
        rcases lt_or_eq_of_le hx.1 with h1 | h1
        · left
          rcases this with h2 | ⟨h2, -⟩
          · exact h2.trans h1
          · rw [h2]; exact h1
        · have h3 := hx.2 h1.symm
          rcases this with h2 | ⟨h2, h4⟩
          · left; rw [← h1]; exact h2
          · right; exact ⟨h2.trans h1, by omega⟩

section
variable {n m : ℕ} (v : Fin n → Fin m → ℚ) (hn : 0 < n)
include hn

def chQ (lab : List ℕ) (q : Fin (rC (VM v) lab)) : Fin m :=
  ⟨(zsL (VM v) lab).getD q 0, (zsL_get v hn lab q q.2).1⟩

def DIn (lab : List ℕ) : ExpansionInput (Fin n) (Fin m) := ⟨rC (VM v) lab, chQ v hn lab, Ps lab⟩

def stOf (lab asg : List ℕ) : ExpansionState (Fin n) (Fin m) (DIn v hn lab) :=
  ⟨fun q => (Ps lab).filter (fun S => ∀ g ∈ S, lg asg g = q + 1),
   (Ps lab).filter (fun S => ∀ g ∈ S, lg asg g = 0)⟩

def AsgOK (lab asg : List ℕ) : Prop :=
  asg.length = m ∧ (∀ g : Fin m, lg asg g ≤ rC (VM v) lab) ∧
    ∀ g g' : Fin m, lg lab g = lg lab g' → 0 < lg lab g → lg asg g = lg asg g'

omit hn in
theorem blk_ne_of (lab : List ℕ) (g : Fin m) : (blk (m := m) lab (lg lab g)).Nonempty := ⟨g, by rw [mem_blk]⟩

theorem mem_bundle (lab asg : List ℕ) (hL : LabOK (m := m) lab) (hA : AsgOK v lab asg)
    (q : Fin (rC (VM v) lab)) (g : Fin m) :
    g ∈ (stOf v hn lab asg).bundle (DIn v hn lab) q ↔
      g = chQ v hn lab q ∨ (0 < lg lab g ∧ lg asg g = q + 1) := by
  simp only [ExpansionState.bundle, Finset.mem_insert, Finset.mem_biUnion, stOf, DIn,
    Finset.mem_filter, id]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨S, ⟨hS, hall⟩, hg⟩
    obtain ⟨b, hb, -, rfl⟩ := (mem_Ps lab S).mp hS
    rw [mem_blk] at hg
    exact ⟨by omega, hall g (by rw [mem_blk]; exact hg)⟩
  · rintro ⟨hpos, hq⟩
    refine ⟨blk lab (lg lab g), ⟨(mem_Ps lab _).mpr ⟨lg lab g, ⟨hpos, hL.2 g⟩, blk_ne_of lab g, rfl⟩,
      fun x hx => ?_⟩, by rw [mem_blk]⟩
    rw [mem_blk] at hx
    rw [hA.2.2 x g hx (by omega)]; exact hq

theorem weights_eq (lab asg : List ℕ) (hL : LabOK (m := m) lab) (hA : AsgOK v lab asg)
    (a : Fin n) (q : Fin (rC (VM v) lab)) :
    (stOf v hn lab asg).weights (Mo v) (DIn v hn lab) a q = (wQ (VM v) lab asg a q : ℝ) := by
  have hb : (stOf v hn lab asg).bundle (DIn v hn lab) q =
      insert (chQ v hn lab q) (univ.filter (fun g : Fin m => 0 < lg lab g ∧ lg asg g = q + 1)) := by
    ext g; rw [mem_bundle v hn lab asg hL hA, Finset.mem_insert, Finset.mem_filter]; simp
  have hc : lg lab (chQ v hn lab q) = 0 := (zsL_get v hn lab q q.2).2
  have hnot : chQ v hn lab q ∉ univ.filter (fun g : Fin m => 0 < lg lab g ∧ lg asg g = q + 1) := by
    simp [hc]
  simp only [ExpansionState.weights, Model.utility, Mo]
  rw [hb, Finset.sum_insert hnot, wQ, mI_VM v hn, sum_range_fin, Finset.sum_filter]
  have : val (VM v) a ((zsL (VM v) lab).getD q 0) = v a (chQ v hn lab q) := val_VM v a (chQ v hn lab q)
  rw [this]; push_cast
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  split_ifs <;> simp [val_VM]

theorem mem_resid (lab asg : List ℕ) (b : ℕ) :
    b ∈ resid (VM v) lab asg ↔ (1 ≤ b ∧ b ≤ m) ∧ (blk (m := m) lab b).Nonempty ∧
      ∀ g : Fin m, lg lab g = b → lg asg g = 0 := by
  simp only [resid, List.mem_filter, mem_labs v hn, Bool.and_eq_true, decide_eq_true_eq,
    cL_VM v hn, Finset.card_pos, List.all_eq_true, List.mem_range, mI_VM v hn, Bool.or_eq_true,
    decide_eq_true_eq, and_assoc]
  apply and_congr Iff.rfl; apply and_congr Iff.rfl; apply and_congr Iff.rfl
  constructor
  · intro h g hg; exact (h g g.2).resolve_left (not_not.mpr hg)
  · intro h g hg
    by_cases e : lg lab g = b
    · exact Or.inr (h ⟨g, hg⟩ e)
    · exact Or.inl e

theorem residual_eq (lab asg : List ℕ) (hA : AsgOK v lab asg) :
    (stOf v hn lab asg).residual = PB lab (resid (VM v) lab asg) := by
  ext S
  simp only [stOf, Finset.mem_filter, mem_PB, mem_resid v hn]
  constructor
  · rintro ⟨hS, hall⟩
    obtain ⟨b, hb, hne, rfl⟩ := (mem_Ps lab S).mp hS
    exact ⟨b, ⟨hb, hne, fun g hg => hall g (by rw [mem_blk]; exact hg)⟩, rfl⟩
  · rintro ⟨b, ⟨hb, hne, hall⟩, rfl⟩
    exact ⟨(mem_Ps lab _).mpr ⟨b, hb, hne, rfl⟩, fun g hg => hall g (by rwa [mem_blk] at hg)⟩

omit hn in
theorem blk_injOn (lab l : List ℕ) (hne : ∀ b ∈ l, (blk (m := m) lab b).Nonempty) :
    Set.InjOn (blk (m := m) lab) (l.toFinset : Set ℕ) := by
  intro b hb b' _ e
  obtain ⟨g, hg⟩ := hne b (List.mem_toFinset.mp hb)
  have hg' : g ∈ blk (m := m) lab b' := e ▸ hg
  rw [mem_blk] at hg hg'; rw [← hg, ← hg']

theorem rp_sub (lab asg : List ℕ) (a : ℕ) (b : ℕ) (hb : b ∈ rp (VM v) lab asg a) :
    b ∈ resid (VM v) lab asg := (List.mem_filter.mp hb).1

theorem resid_ne (lab asg : List ℕ) : ∀ b ∈ resid (VM v) lab asg, (blk (m := m) lab b).Nonempty :=
  fun b hb => ((mem_resid v hn lab asg b).mp hb).2.1

theorem resid_nodup (lab asg : List ℕ) : (resid (VM v) lab asg).Nodup := by
  apply List.Nodup.filter
  simp only [labs]
  exact (List.nodup_range).map (fun a b h => by omega)

theorem rp_nodup (lab asg : List ℕ) (a : ℕ) : (rp (VM v) lab asg a).Nodup :=
  (resid_nodup v hn lab asg).filter _

theorem Rplus_eq (lab asg : List ℕ) (hA : AsgOK v lab asg) (a : Fin n) :
    (stOf v hn lab asg).Rplus (Mo v) a = PB lab (rp (VM v) lab asg a) := by
  unfold ExpansionState.Rplus
  rw [residual_eq v hn lab asg hA]
  ext S
  simp only [Finset.mem_filter, mem_PB, rp, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨b, hb, rfl⟩, hu⟩
    refine ⟨b, ⟨hb, ?_⟩, rfl⟩
    rw [← uL_real v hn] at hu; exact_mod_cast hu
  · rintro ⟨b, ⟨hb, hu⟩, rfl⟩
    refine ⟨⟨b, hb, rfl⟩, ?_⟩
    rw [← uL_real v hn]; exact_mod_cast hu

theorem PB_card (lab l : List ℕ) (hnd : l.Nodup) (hne : ∀ b ∈ l, (blk (m := m) lab b).Nonempty) :
    (PB (m := m) lab l).card = l.length := by
  rw [PB, Finset.card_image_of_injOn (blk_injOn lab l hne), List.toFinset_card_of_nodup hnd]

theorem PB_sum (lab l : List ℕ) (hnd : l.Nodup) (hne : ∀ b ∈ l, (blk (m := m) lab b).Nonempty)
    (a : Fin n) : ∑ S ∈ PB (m := m) lab l, (Mo v).utility a S = (((l.map (uL (VM v) lab a)).sum : ℚ) : ℝ) := by
  rw [PB, Finset.sum_image (blk_injOn lab l hne), ← List.sum_toFinset _ hnd]
  push_cast
  exact Finset.sum_congr rfl fun b _ => (uL_real v hn lab a b).symm

theorem rv_eq (lab asg : List ℕ) (hA : AsgOK v lab asg) (a : Fin n) :
    (stOf v hn lab asg).residualValue (Mo v) a = (rv (VM v) lab asg a : ℝ) := by
  unfold ExpansionState.residualValue
  rw [Rplus_eq v hn lab asg hA, rv]
  exact PB_sum v hn lab _ (rp_nodup v hn lab asg a)
    (fun b hb => resid_ne v hn lab asg b (rp_sub v hn lab asg a b hb)) a

theorem Rplus_card (lab asg : List ℕ) (hA : AsgOK v lab asg) (a : Fin n) :
    ((stOf v hn lab asg).Rplus (Mo v) a).card = (rp (VM v) lab asg a).length := by
  rw [Rplus_eq v hn lab asg hA]
  exact PB_card hn lab _ (rp_nodup v hn lab asg a)
    (fun b hb => resid_ne v hn lab asg b (rp_sub v hn lab asg a b hb))

theorem mv_eq (lab asg : List ℕ) (hL : LabOK (m := m) lab) (hA : AsgOK v lab asg)
    (G : CoverMatching (rC (VM v) lab) (Fin n)) :
    matchingValue ((stOf v hn lab asg).weights (Mo v) (DIn v hn lab)) G =
      ((∑ r : Fin (rC (VM v) lab), wQ (VM v) lab asg (G.recipient r) r : ℚ) : ℝ) := by
  unfold matchingValue; push_cast
  exact Finset.sum_congr rfl fun r _ => weights_eq v hn lab asg hL hA _ r

/-- the forced optimum for chore `q` pinned to agent `a` -/
theorem forced_at {solve : Solver} (hS : SolveSpec solve) (lab asg : List ℕ) (hL : LabOK (m := m) lab)
    (hA : AsgOK v lab asg) (hk : rC (VM v) lab ≤ n) (q : Fin (rC (VM v) lab)) (a : Fin n) :
    ∃ F : CoverMatching (rC (VM v) lab) (Fin n), F.recipient q = a ∧
      (∀ r : Fin (rC (VM v) lab), (fSol solve (VM v) lab asg q a).getD r 0 = F.recipient r) ∧
      (fScore solve (VM v) lab asg q a : ℝ) =
        matchingValue ((stOf v hn lab asg).weights (Mo v) (DIn v hn lab)) F +
          (stOf v hn lab asg).residualValue (Mo v) a ∧
      ∀ G : CoverMatching (rC (VM v) lab) (Fin n), G.recipient q = a →
        matchingValue ((stOf v hn lab asg).weights (Mo v) (DIn v hn lab)) G ≤
          matchingValue ((stOf v hn lab asg).weights (Mo v) (DIn v hn lab)) F := by
  obtain ⟨F, hFi, hFq, hFs, hFo⟩ := forced_gen hS n (rC (VM v) lab) hk
    (fun c r => wQ (VM v) lab asg c r) q a
  have hsol : fSol solve (VM v) lab asg q a =
      solve (gmat n (forcedEnt (rC (VM v) lab) (fun c r => wQ (VM v) lab asg c r) q a)) := by
    rw [fSol, nA_VM]; rfl
  refine ⟨⟨F, hFi⟩, hFq, fun r => by rw [hsol]; exact hFs r, ?_, fun G hG => ?_⟩
  · rw [mv_eq v hn lab asg hL hA, rv_eq v hn lab asg hA, fScore, Rat.cast_add]
    congr 2
    rw [show (zsL (VM v) lab).length = rC (VM v) lab from rfl, sum_range_fin]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hsol, hFs r]
  · rw [mv_eq v hn lab asg hL hA, mv_eq v hn lab asg hL hA]
    exact_mod_cast hFo G.recipient G.injective_recipient hG

theorem mem_prs (lab : List ℕ) (q a : ℕ) : (q, a) ∈ prs (VM v) lab ↔ q < rC (VM v) lab ∧ a < n := by
  simp [prs, nA_VM, rC]

theorem best_spec (solve : Solver) (lab asg : List ℕ) (hk0 : 0 < rC (VM v) lab) :
    (best solve (VM v) lab asg).1 < rC (VM v) lab ∧ (best solve (VM v) lab asg).2 < n ∧
      ∀ p ∈ prs (VM v) lab, lexLe (keyF solve (VM v) lab asg p) (keyF solve (VM v) lab asg
        (best solve (VM v) lab asg)) = true := by
  have hne : prs (VM v) lab ≠ [] := fun h => by
    have := (mem_prs v hn lab 0 0).mpr ⟨hk0, hn⟩; rw [h] at this; simp at this
  obtain ⟨p, hp, hmax⟩ := exists_lexmax (keyF solve (VM v) lab asg) _ hne
  have hf : (prs (VM v) lab).filter (fun p => (prs (VM v) lab).all
      (fun p' => lexLe (keyF solve (VM v) lab asg p') (keyF solve (VM v) lab asg p))) ≠ [] := by
    intro h
    have : p ∈ (prs (VM v) lab).filter (fun p => (prs (VM v) lab).all
      (fun p' => lexLe (keyF solve (VM v) lab asg p') (keyF solve (VM v) lab asg p))) := by
      rw [List.mem_filter, List.all_eq_true]; exact ⟨hp, hmax⟩
    rw [h] at this; simp at this
  have hb : best solve (VM v) lab asg ∈ _ := headD_mem hf (0, 0)
  rw [List.mem_filter, List.all_eq_true] at hb
  obtain ⟨h1, h2⟩ := hb
  have h1' := (mem_prs v hn lab _ _).mp h1
  exact ⟨h1'.1, h1'.2, h2⟩

/-- the selected pair satisfies the two optimality clauses of Equation (3) -/
theorem best_cond {solve : Solver} (hS : SolveSpec solve) (lab asg : List ℕ) (hL : LabOK (m := m) lab)
    (hA : AsgOK v lab asg) (hk : rC (VM v) lab ≤ n) (hk0 : 0 < rC (VM v) lab) :
    ∃ (q : Fin (rC (VM v) lab)) (F : CoverMatching (rC (VM v) lab) (Fin n)),
      (q : ℕ) = (best solve (VM v) lab asg).1 ∧ (F.recipient q : ℕ) = (best solve (VM v) lab asg).2 ∧
      (∀ r : Fin (rC (VM v) lab), (fSol solve (VM v) lab asg (best solve (VM v) lab asg).1
        (best solve (VM v) lab asg).2).getD r 0 = F.recipient r) ∧
      (∀ (G : CoverMatching (rC (VM v) lab) (Fin n)) (p : Fin (rC (VM v) lab)),
        matchingValue ((stOf v hn lab asg).weights (Mo v) (DIn v hn lab)) G +
            (stOf v hn lab asg).residualValue (Mo v) (G.recipient p) ≤
          matchingValue ((stOf v hn lab asg).weights (Mo v) (DIn v hn lab)) F +
            (stOf v hn lab asg).residualValue (Mo v) (F.recipient q)) ∧
      (∀ (G : CoverMatching (rC (VM v) lab) (Fin n)) (p : Fin (rC (VM v) lab)),
        matchingValue ((stOf v hn lab asg).weights (Mo v) (DIn v hn lab)) G +
            (stOf v hn lab asg).residualValue (Mo v) (G.recipient p) =
          matchingValue ((stOf v hn lab asg).weights (Mo v) (DIn v hn lab)) F +
            (stOf v hn lab asg).residualValue (Mo v) (F.recipient q) →
        ((stOf v hn lab asg).Rplus (Mo v) (G.recipient p)).card ≤
          ((stOf v hn lab asg).Rplus (Mo v) (F.recipient q)).card) := by
  obtain ⟨hq, ha, hmax⟩ := best_spec v hn solve lab asg hk0
  set B := best solve (VM v) lab asg with hB
  let q : Fin (rC (VM v) lab) := ⟨B.1, hq⟩
  let a : Fin n := ⟨B.2, ha⟩
  obtain ⟨F, hFq, hFs, hFsc, -⟩ := forced_at v hn hS lab asg hL hA hk q a
  -- every pair is dominated by its forced score
  have hdom : ∀ (G : CoverMatching (rC (VM v) lab) (Fin n)) (p : Fin (rC (VM v) lab)),
      matchingValue ((stOf v hn lab asg).weights (Mo v) (DIn v hn lab)) G +
          (stOf v hn lab asg).residualValue (Mo v) (G.recipient p) ≤
        (fScore solve (VM v) lab asg p (G.recipient p) : ℝ) := by
    intro G p
    obtain ⟨F', -, -, hsc, hopt⟩ := forced_at v hn hS lab asg hL hA hk p (G.recipient p)
    rw [hsc]; linarith [hopt G rfl]
  have hkey : ∀ p : Fin (rC (VM v) lab), ∀ b : Fin n,
      lexLe (keyF solve (VM v) lab asg (p, b)) (keyF solve (VM v) lab asg B) = true :=
    fun p b => hmax _ ((mem_prs v hn lab p b).mpr ⟨p.2, b.2⟩)
  have hFq' : F.recipient q = a := hFq
  have hsc : (fScore solve (VM v) lab asg B.1 B.2 : ℝ) =
      matchingValue ((stOf v hn lab asg).weights (Mo v) (DIn v hn lab)) F +
        (stOf v hn lab asg).residualValue (Mo v) (F.recipient q) := by
    rw [hFq']; exact hFsc
  refine ⟨q, F, rfl, by rw [hFq], hFs, ?_, ?_⟩
  · intro G p
    have h1 := hdom G p
    have h2 := (lexLe_iff _ _).mp (hkey p (G.recipient p))
    simp only [keyF] at h2
    have h3 : (fScore solve (VM v) lab asg p (G.recipient p) : ℝ) ≤ fScore solve (VM v) lab asg B.1 B.2 := by
      rcases h2 with h | ⟨h, -⟩
      · exact_mod_cast h.le
      · exact_mod_cast h.le
    linarith
  · intro G p heq
    have h1 := hdom G p
    have h2 := (lexLe_iff _ _).mp (hkey p (G.recipient p))
    simp only [keyF] at h2
    rw [Rplus_card v hn lab asg hA, Rplus_card v hn lab asg hA, hFq']
    rcases h2 with h | ⟨_, h⟩
    · exfalso
      have : (fScore solve (VM v) lab asg p (G.recipient p) : ℝ) < fScore solve (VM v) lab asg B.1 B.2 := by
        exact_mod_cast h
      linarith
    · exact h

omit hn in
theorem mem_PB_blk (lab l : List ℕ) (b : ℕ) (hne : (blk (m := m) lab b).Nonempty) :
    blk (m := m) lab b ∈ PB lab l ↔ b ∈ l := by
  rw [mem_PB]
  constructor
  · rintro ⟨b', hb', e⟩
    obtain ⟨g, hg⟩ := hne
    have hg' : g ∈ blk (m := m) lab b' := e ▸ hg
    rw [mem_blk] at hg hg'; rw [← hg, hg']; exact hb'
  · intro hb; exact ⟨b, hb, rfl⟩

theorem lg_a7Step (solve : Solver) (lab asg : List ℕ) (g : Fin m) :
    lg (a7Step solve (VM v) lab asg) g =
      if lg asg g = 0 ∧ lg lab g ∈ rp (VM v) lab asg (best solve (VM v) lab asg).2 then
        (best solve (VM v) lab asg).1 + 1 else lg asg g := by
  rw [a7Step, mI_VM v hn, lg_rmap _ _ g.2]

theorem lg_a7Step' (solve : Solver) (lab asg : List ℕ) (g : Fin m) :
    lg (a7Step solve (VM v) lab asg) g =
      if lg lab g ∈ rp (VM v) lab asg (best solve (VM v) lab asg).2 then
        (best solve (VM v) lab asg).1 + 1 else lg asg g := by
  rw [lg_a7Step v hn]
  by_cases h : lg lab g ∈ rp (VM v) lab asg (best solve (VM v) lab asg).2
  · have := ((mem_resid v hn lab asg _).mp (rp_sub v hn lab asg _ _ h)).2.2 g rfl
    simp [h, this]
  · simp [h]

theorem a7_asgOK (solve : Solver) (lab asg : List ℕ) (hA : AsgOK v lab asg) (hk0 : 0 < rC (VM v) lab) :
    AsgOK v lab (a7Step solve (VM v) lab asg) := by
  have hq := (best_spec v hn solve lab asg hk0).1
  refine ⟨by simp [a7Step, mI_VM v hn], fun g => ?_, fun g g' e hpos => ?_⟩
  · rw [lg_a7Step' v hn]; split
    · omega
    · exact hA.2.1 g
  · rw [lg_a7Step' v hn, lg_a7Step' v hn, e, hA.2.2 g g' e hpos]

theorem a7_fix (solve : Solver) (lab asg : List ℕ) (hA : AsgOK v lab asg)
    (h : rp (VM v) lab asg (best solve (VM v) lab asg).2 = []) : a7Step solve (VM v) lab asg = asg := by
  apply List.ext_getElem (by simp [a7Step, mI_VM v hn, hA.1])
  intro g h1 h2
  have hg : g < m := by rw [hA.1] at h2; exact h2
  have e := lg_a7Step v hn solve lab asg ⟨g, hg⟩
  rw [h] at e
  simp only [List.not_mem_nil, and_false, if_false] at e
  simp only [lg, List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at e; exact e

theorem a7_resid_lt (solve : Solver) (lab asg : List ℕ) (hk0 : 0 < rC (VM v) lab)
    (h : rp (VM v) lab asg (best solve (VM v) lab asg).2 ≠ []) :
    (resid (VM v) lab (a7Step solve (VM v) lab asg)).length < (resid (VM v) lab asg).length := by
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ h
  have hbr := rp_sub v hn lab asg _ b hb
  unfold resid
  have hbl : b ∈ labs (VM v) := (mem_labs v hn b).mpr ((mem_resid v hn lab asg b).mp hbr).1
  apply filter_len_lt (labs (VM v)) _ _ ?_ b hbl
  · exact (List.mem_filter.mp hbr).2
  · -- b is no longer residual
    obtain ⟨-, ⟨g, hg⟩, -⟩ := (mem_resid v hn lab asg b).mp hbr
    rw [mem_blk] at hg
    have : ¬ (b ∈ resid (VM v) lab (a7Step solve (VM v) lab asg)) := by
      rw [mem_resid v hn]
      rintro ⟨-, -, hall⟩
      have := hall g hg
      rw [lg_a7Step' v hn, hg, if_pos hb] at this; omega
    by_contra hc
    refine this (List.mem_filter.mpr ⟨hbl, ?_⟩)
    simp only [Bool.not_eq_false] at hc
    exact hc
  · intro b' hb' h'
    have h'' : b' ∈ resid (VM v) lab (a7Step solve (VM v) lab asg) := List.mem_filter.mpr ⟨hb', h'⟩
    rw [mem_resid v hn] at h''
    obtain ⟨h1, h2, h3⟩ := h''
    have : b' ∈ resid (VM v) lab asg := by
      rw [mem_resid v hn]
      refine ⟨h1, h2, fun g hg => ?_⟩
      have := h3 g hg
      rw [lg_a7Step' v hn] at this
      split at this
      · omega
      · exact this
    exact (List.mem_filter.mp this).2

theorem a7_state (solve : Solver) (lab asg : List ℕ) (hA : AsgOK v lab asg)
    (q : Fin (DIn v hn lab).k) (hq : (q : ℕ) = (best solve (VM v) lab asg).1)
    (a : Fin n) (ha : (a : ℕ) = (best solve (VM v) lab asg).2) :
    (stOf v hn lab (a7Step solve (VM v) lab asg)).attached =
        Function.update (stOf v hn lab asg).attached q
          ((stOf v hn lab asg).attached q ∪ (stOf v hn lab asg).Rplus (Mo v) a) ∧
      (stOf v hn lab (a7Step solve (VM v) lab asg)).residual =
        (stOf v hn lab asg).residual \ (stOf v hn lab asg).Rplus (Mo v) a := by
  set Rp := rp (VM v) lab asg (best solve (VM v) lab asg).2 with hRp
  have hR : (stOf v hn lab asg).Rplus (Mo v) a = PB lab Rp := by
    rw [Rplus_eq v hn lab asg hA, ha]
  have hpt : ∀ b, ∀ g : Fin m, lg lab g = b →
      lg (a7Step solve (VM v) lab asg) g = if b ∈ Rp then (best solve (VM v) lab asg).1 + 1 else lg asg g := by
    intro b g hg; rw [lg_a7Step' v hn, hg]
  have hz : ∀ b ∈ Rp, ∀ g : Fin m, lg lab g = b → lg asg g = 0 := fun b hb =>
    ((mem_resid v hn lab asg b).mp (rp_sub v hn lab asg _ b hb)).2.2
  have hPB : ∀ S ∈ PB (m := m) lab Rp, S ∈ Ps lab := by
    intro S hS
    obtain ⟨b, hb, rfl⟩ := (mem_PB lab Rp S).mp hS
    obtain ⟨h1, h2, -⟩ := (mem_resid v hn lab asg b).mp (rp_sub v hn lab asg _ b hb)
    exact (mem_Ps lab _).mpr ⟨b, h1, h2, rfl⟩
  rw [hR]
  constructor
  · funext q'
    ext S
    rw [Function.update_apply]
    by_cases hSP : S ∈ Ps lab
    · obtain ⟨b, hb, hne, rfl⟩ := (mem_Ps lab S).mp hSP
      obtain ⟨g0, hg0⟩ := hne
      rw [mem_blk] at hg0
      simp only [stOf, Finset.mem_filter, hSP, true_and]
      by_cases hbR : b ∈ Rp
      · have hin : blk lab b ∈ PB (m := m) lab Rp := (mem_PB_blk lab Rp b ⟨g0, by rw [mem_blk]; exact hg0⟩).mpr hbR
        have hall : ∀ g ∈ blk (m := m) lab b, lg (a7Step solve (VM v) lab asg) g = (best solve (VM v) lab asg).1 + 1 :=
          fun g hg => by rw [hpt b g ((mem_blk _ _ _).mp hg), if_pos hbR]
        split
        · next e =>
          subst e
          simp only [Finset.mem_union, Finset.mem_filter, hin, or_true, iff_true]
          intro g hg; rw [hall g hg, hq]
        · next e =>
          constructor
          · intro h; have := h g0 (by rw [mem_blk]; exact hg0); rw [hall g0 (by rw [mem_blk]; exact hg0)] at this
            exact absurd (Fin.ext (by rw [hq]; omega)) e
          · intro h; have := (Finset.mem_filter.mp h).2 g0 (by rw [mem_blk]; exact hg0)
            rw [hz b hbR g0 hg0] at this; omega
      · have hnin : blk lab b ∉ PB (m := m) lab Rp := fun h =>
          hbR ((mem_PB_blk lab Rp b ⟨g0, by rw [mem_blk]; exact hg0⟩).mp h)
        have hall : ∀ g ∈ blk (m := m) lab b, lg (a7Step solve (VM v) lab asg) g = lg asg g :=
          fun g hg => by rw [hpt b g ((mem_blk _ _ _).mp hg), if_neg hbR]
        have key : ∀ x, (∀ g ∈ blk (m := m) lab b, lg (a7Step solve (VM v) lab asg) g = x) ↔
            (∀ g ∈ blk (m := m) lab b, lg asg g = x) :=
          fun x => forall₂_congr fun g hg => by rw [hall g hg]
        split
        · next e => subst e; simp only [Finset.mem_union, Finset.mem_filter, hnin, or_false, hSP, true_and, key]
        · simp only [Finset.mem_filter, hSP, true_and, key]
    · simp only [stOf, Finset.mem_filter, hSP, false_and, false_iff]
      split
      · simp only [Finset.mem_union, Finset.mem_filter, hSP, false_and, false_or]
        exact fun h => hSP (hPB S h)
      · simp [hSP]
  · ext S
    simp only [stOf, Finset.mem_filter, Finset.mem_sdiff]
    by_cases hSP : S ∈ Ps lab
    · obtain ⟨b, hb, hne, rfl⟩ := (mem_Ps lab S).mp hSP
      obtain ⟨g0, hg0⟩ := hne
      rw [mem_blk] at hg0
      by_cases hbR : b ∈ Rp
      · have hin : blk lab b ∈ PB (m := m) lab Rp := (mem_PB_blk lab Rp b ⟨g0, by rw [mem_blk]; exact hg0⟩).mpr hbR
        simp only [hin, not_true_eq_false, and_false, iff_false, not_and]
        intro _ h
        have := h g0 (by rw [mem_blk]; exact hg0)
        rw [hpt b g0 hg0, if_pos hbR] at this; omega
      · have hnin : blk lab b ∉ PB (m := m) lab Rp := fun h =>
          hbR ((mem_PB_blk lab Rp b ⟨g0, by rw [mem_blk]; exact hg0⟩).mp h)
        simp only [hnin, not_false_eq_true, and_true]
        apply and_congr Iff.rfl
        exact forall₂_congr fun g hg => by rw [hpt b g ((mem_blk _ _ _).mp hg), if_neg hbR]
    · simp [hSP]

theorem a7_expansion {solve : Solver} (hS : SolveSpec solve) (lab asg : List ℕ) (hL : LabOK (m := m) lab)
    (hA : AsgOK v lab asg) (hk : rC (VM v) lab ≤ n) (hk0 : 0 < rC (VM v) lab)
    (hne : rp (VM v) lab asg (best solve (VM v) lab asg).2 ≠ []) :
    ExpansionStep (Mo v) (DIn v hn lab) (stOf v hn lab asg) (stOf v hn lab (a7Step solve (VM v) lab asg)) := by
  obtain ⟨q, F, hq, hFq, -, C1, C2⟩ := best_cond v hn hS lab asg hL hA hk hk0
  obtain ⟨h1, h2⟩ := a7_state v hn solve lab asg hA q hq (F.recipient q) hFq
  refine ⟨F, q, C1, C2, ?_, h1, h2⟩
  rw [← Finset.card_pos, Rplus_card v hn lab asg hA, hFq]
  exact List.length_pos_of_ne_nil hne

theorem a7_terminal {solve : Solver} (hS : SolveSpec solve) (lab asg : List ℕ) (hL : LabOK (m := m) lab)
    (hA : AsgOK v lab asg) (hk : rC (VM v) lab ≤ n) (hk0 : 0 < rC (VM v) lab)
    (hR : rp (VM v) lab asg (best solve (VM v) lab asg).2 = []) :
    ∃ F : CoverMatching (rC (VM v) lab) (Fin n),
      (∀ r : Fin (rC (VM v) lab), (fSol solve (VM v) lab asg (best solve (VM v) lab asg).1
        (best solve (VM v) lab asg).2).getD r 0 = F.recipient r) ∧
      ExpansionTerminal (Mo v) (DIn v hn lab) (stOf v hn lab asg) F := by
  obtain ⟨q, F, hq, hFq, hFs, C1, C2⟩ := best_cond v hn hS lab asg hL hA hk hk0
  refine ⟨F, hFs, q, C1, C2, ?_⟩
  rw [Rplus_card v hn lab asg hA, hFq, hR]; rfl

theorem asgOK0 (lab : List ℕ) : AsgOK v lab (asg0 (VM v)) := by
  have h0 : ∀ g : Fin m, lg (asg0 (VM v)) g = 0 := fun g => by rw [asg0, mI_VM v hn, lg_rmap _ _ g.2]
  exact ⟨by simp [asg0, mI_VM v hn], fun g => by rw [h0]; omega, fun g g' _ _ => by rw [h0, h0]⟩

theorem stOf0 (lab : List ℕ) :
    stOf v hn lab (asg0 (VM v)) = (⟨fun _ => ∅, (DIn v hn lab).P⟩ : ExpansionState (Fin n) (Fin m) (DIn v hn lab)) := by
  have h0 : ∀ g : Fin m, lg (asg0 (VM v)) g = 0 := fun g => by rw [asg0, mI_VM v hn, lg_rmap _ _ g.2]
  simp only [stOf, DIn, ExpansionState.mk.injEq]
  constructor
  · funext q; ext S
    simp only [Finset.mem_filter, h0, Finset.notMem_empty, iff_false, not_and]
    intro hS hall
    obtain ⟨b, -, ⟨g, hg⟩, rfl⟩ := (mem_Ps lab S).mp hS
    have := hall g hg; omega
  · ext S; simp [h0]

theorem a7_iter {solve : Solver} (hS : SolveSpec solve) (lab : List ℕ) (hL : LabOK (m := m) lab)
    (hk : rC (VM v) lab ≤ n) (hk0 : 0 < rC (VM v) lab) :
    ∀ k asg, AsgOK v lab asg → (resid (VM v) lab asg).length ≤ k →
      Relation.ReflTransGen (ExpansionStep (Mo v) (DIn v hn lab)) (stOf v hn lab asg)
          (stOf v hn lab ((a7Step solve (VM v) lab)^[k] asg)) ∧
        AsgOK v lab ((a7Step solve (VM v) lab)^[k] asg) ∧
        rp (VM v) lab ((a7Step solve (VM v) lab)^[k] asg)
          (best solve (VM v) lab ((a7Step solve (VM v) lab)^[k] asg)).2 = [] := by
  intro k
  induction k with
  | zero =>
    intro asg hA hlen
    have : resid (VM v) lab asg = [] := List.eq_nil_of_length_eq_zero (by omega)
    refine ⟨Relation.ReflTransGen.refl, hA, ?_⟩
    simp only [Function.iterate_zero, id, rp, this, List.filter_nil]
  | succ k ih =>
    intro asg hA hlen
    by_cases hR : rp (VM v) lab asg (best solve (VM v) lab asg).2 = []
    · rw [Function.iterate_fixed (a7_fix v hn solve lab asg hA hR)]
      exact ⟨Relation.ReflTransGen.refl, hA, hR⟩
    · rw [Function.iterate_succ_apply]
      have hst := a7_expansion v hn hS lab asg hL hA hk hk0 hR
      have hlt := a7_resid_lt v hn solve lab asg hk0 hR
      obtain ⟨r1, r2, r3⟩ := ih _ (a7_asgOK v hn solve lab asg hA hk0) (by omega)
      exact ⟨Relation.ReflTransGen.head hst r1, r2, r3⟩

theorem a7_output {solve : Solver} (hS : SolveSpec solve) (lab : List ℕ) (hL : LabOK (m := m) lab)
    (hk : rC (VM v) lab ≤ n) (hk0 : 0 < rC (VM v) lab) :
    ∃ F : CoverMatching (rC (VM v) lab) (Fin n),
      (∀ r : Fin (rC (VM v) lab), (fSol solve (VM v) lab (a7Loop solve (VM v) lab)
        (best solve (VM v) lab (a7Loop solve (VM v) lab)).1
        (best solve (VM v) lab (a7Loop solve (VM v) lab)).2).getD r 0 = F.recipient r) ∧
      Algorithm7Output (Mo v) (DIn v hn lab) (stOf v hn lab (a7Loop solve (VM v) lab)) F ∧
      AsgOK v lab (a7Loop solve (VM v) lab) := by
  have hlen : (resid (VM v) lab (asg0 (VM v))).length ≤ mI (VM v) := by
    unfold resid; exact (List.length_filter_le _ _).trans (by simp [labs])
  obtain ⟨r1, r2, r3⟩ := a7_iter v hn hS lab hL hk hk0 _ _ (asgOK0 v hn lab) hlen
  obtain ⟨F, hFs, hT⟩ := a7_terminal v hn hS lab _ hL r2 hk hk0 r3
  refine ⟨F, hFs, ⟨?_, hT⟩, r2⟩
  rw [← stOf0 v hn lab]
  exact r1

end

end MixedEFM.PolyAlg


-- ===== Final =====

open MixedEFM MixedEFM.Alg Finset

namespace MixedEFM.PolyAlg

/-! ## The complete algorithm -/

def outI (solve : Solver) (V : Mat) : List ℕ :=
  (List.range (mI V)).map (fun g => lg ((rowsRound solve V (lab3 V))^[mI V + 1] (asg0 V)) g - 1)

def packOwn (solve : Solver) (V : Mat) (lab bl : List ℕ) : List ℕ :=
  (packRound solve V lab bl)^[mI V] (asg0 V)

def outII1 (solve : Solver) (V : Mat) : List ℕ :=
  (List.range (mI V)).map (fun g =>
    lg (packOwn solve V (labF V) (resid V (labF V) (asg0 V))) g - 1)

def out2 (solve : Solver) (V : Mat) (lab : List ℕ) : List ℕ :=
  (List.range (mI V)).map (fun g =>
    if lg lab g = 0 then
      (fSol solve V lab (a7Loop solve V lab) (best solve V lab (a7Loop solve V lab)).1
        (best solve V lab (a7Loop solve V lab)).2).getD ((zsL V lab).idxOf g) 0
    else if 0 < lg (a7Loop solve V lab) g then
      (fSol solve V lab (a7Loop solve V lab) (best solve V lab (a7Loop solve V lab)).1
        (best solve V lab (a7Loop solve V lab)).2).getD (lg (a7Loop solve V lab) g - 1) 0
    else lg (packOwn solve V lab (resid V lab (a7Loop solve V lab))) g - 1)

def outII2 (solve : Solver) (V : Mat) : List ℕ := out2 solve V (labF V)

def isCaseI (V : Mat) : Bool :=
  decide (nA V ≤ (zsL V (lab3 V)).length) || (labs V).all (fun b => decide (cL V (lab3 V) b = 0))

def algV (solve : Solver) (V : Mat) : List ℕ :=
  if isCaseI V then outI solve V
  else if (zsL V (labF V)).length = 0 then outII1 solve V else outII2 solve V

section
variable {n m : ℕ} (v : Fin n → Fin m → ℚ) (hn : 0 < n)
include hn

theorem out_ok (X : Fin n → Finset (Fin m)) (hP : Parts (univ : Finset (Fin m)) X)
    (he : Efficient (Mo v) X) (ha : Accept (Mo v) X) (out : List ℕ) (hl : out.length = m)
    (hg : ∀ g : Fin m, ∃ i : Fin n, lg out g = i ∧ g ∈ X i) :
    ∃ A : Allocation (Fin n) (Fin m), out = List.ofFn (fun g => (A.owner g : ℕ)) ∧
      Fairness.EF1 (Mo v) A ∧ Fairness.EnvyFreeable (Mo v) A := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let A : Allocation (Fin n) (Fin m) := ⟨fun g => Classical.choose (hg g)⟩
  have hA : ∀ g : Fin m, lg out g = A.owner g ∧ g ∈ X (A.owner g) := fun g => Classical.choose_spec (hg g)
  refine ⟨A, ?_, finishOf (Mo v) A X (fun i => ?_) he ha⟩
  · apply List.ext_getElem (by simp [hl])
    intro g h1 h2
    have := (hA ⟨g, by omega⟩).1
    simp only [lg, List.getD_eq_getElem _ _ h1] at this
    simp [this]
  · ext g
    simp only [Allocation.bundle, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro rfl; exact (hA g).2
    · intro hg'
      by_contra hne
      exact Finset.disjoint_left.mp (hP.2.1 _ _ hne) (hA g).2 hg'

theorem lg_asg0 (g : Fin m) : lg (asg0 (VM v)) g = 0 := by rw [asg0, mI_VM v hn, lg_rmap _ _ g.2]

theorem len_asg0 : (asg0 (VM v)).length = m := by simp [asg0, mI_VM v hn]

/-! ### Case I -/

theorem blk_labR0 (L : List ℕ) (b : ℕ) : blk (m := m) (labR (VM v) L (asg0 (VM v))) b = blk L b := by
  ext g; rw [mem_blk, mem_blk, lg_labR v hn _ _ _ g.2, lg_asg0 v hn, if_pos rfl]

theorem caseI_ok {solve : Solver} (hS : SolveSpec solve)
    (hc : n ≤ (Zs (m := m) (lab3 (VM v))).card ∨ Ps (m := m) (lab3 (VM v)) = ∅) :
    ∃ X : Fin n → Finset (Fin m), Parts (univ : Finset (Fin m)) X ∧ Efficient (Mo v) X ∧ Accept (Mo v) X ∧
      ∀ g : Fin m, ∃ i : Fin n, lg (outI solve (VM v)) g = i ∧ g ∈ X i := by
  set L := lab3 (VM v) with hL
  obtain ⟨hI, hOne, -⟩ := lab3_spec v hn
  have hZ : Zs (m := m) (labR (VM v) L (asg0 (VM v))) = Zs L := blk_labR0 v hn L 0
  have hP : Ps (m := m) (labR (VM v) L (asg0 (VM v))) = Ps L := by
    unfold Ps; rw [show blk (m := m) (labR (VM v) L (asg0 (VM v))) = blk L from funext (blk_labR0 v hn L)]
  have hZm : (Zs (m := m) L).card < m + 1 := Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))
  have hat : AtomR (m := m) L (asg0 (VM v)) := fun g g' _ _ => by rw [lg_asg0 v hn, lg_asg0 v hn]
  have := rows_loop v hn hS L hI.1.2 (lab3_legal v hn) hOne (mI (VM v) + 1) (asg0 (VM v))
    (len_asg0 v hn) hat (by rw [hZ, hP]; exact hc) (by rw [hZ, mI_VM v hn]; exact hZm)
  obtain ⟨-, -, -, hok⟩ := this
  rw [hZ, hP] at hok
  obtain ⟨hpart, heff, hacc, -⟩ := hok
  rw [region_univ L hI.1] at hpart
  refine ⟨_, hpart, heff, hacc, fun g => ?_⟩
  obtain ⟨i, hi⟩ := hpart.2.2 g (Finset.mem_univ g)
  refine ⟨i, ?_, hi⟩
  simp only [newB, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rw [outI, lg_rmap _ _ (by rw [mI_VM v hn]; exact g.2), ← hL, hi.2]; rfl

/-! ### Packing the residual meta-goods -/

theorem remB0 (lab bl : List ℕ) : remB (VM v) lab bl (asg0 (VM v)) = bl := by
  apply List.filter_eq_self.mpr
  intro b _
  simp only [List.all_eq_true, List.mem_range, mI_VM v hn, Bool.or_eq_true, decide_eq_true_eq]
  intro g hg; right; exact lg_asg0 v hn ⟨g, hg⟩

theorem pack_res {solve : Solver} (hS : SolveSpec solve) (lab asg : List ℕ) (hI : Inv1 v lab) :
    PositivePack (Mo v) (PB lab (resid (VM v) lab asg))
      (newB (n := n) (asg0 (VM v)) (packOwn solve (VM v) lab (resid (VM v) lab asg))) := by
  set bl := resid (VM v) lab asg
  have hnd : bl.Nodup := resid_nodup v hn lab asg
  have hne : ∀ b ∈ bl, (blk (m := m) lab b).Nonempty := resid_ne v hn lab asg
  have hmeta : ∀ b ∈ bl, ∃ i, 0 ≤ qU v i (blk lab b) := by
    intro b hb
    obtain ⟨hb1, hne', -⟩ := (mem_resid v hn lab asg b).mp hb
    exact hI.2.2 b (by omega) hne'
  have hat : Atom (m := m) lab bl (asg0 (VM v)) := fun b _ g g' _ _ => by rw [lg_asg0 v hn, lg_asg0 v hn]
  have hlen : (remB (VM v) lab bl (asg0 (VM v))).length ≤ mI (VM v) := by
    rw [remB0 v hn]; unfold bl resid; exact (List.length_filter_le _ _).trans (by simp [labs])
  have := packLoop_spec v hn hS lab bl hnd hne hmeta (mI (VM v)) (asg0 (VM v)) (len_asg0 v hn) hat hlen
  rw [remB0 v hn] at this
  exact this.2.2.2.2

theorem accept_of_pack {P : Finset (Finset (Fin m))} {Y : Fin n → Finset (Fin m)}
    (h : PositivePack (Mo v) P Y) (hmin : ∀ S ∈ P, Bundles.GoodMinimal (Mo v) S) : Accept (Mo v) Y := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  intro i j
  by_cases e : i = j
  · left; rw [e]
  rcases acceptGoods h hmin i j e with h1 | ⟨g, hg, h2⟩
  · left; exact h1
  · right
    refine ⟨g, Finset.mem_union_right _ hg, ?_⟩
    have : g ∉ Y i := fun h' => Finset.disjoint_left.mp (h.1.2.1 i j e) h' hg
    rw [Finset.erase_eq_of_notMem this]; exact h2

/-! ### Case II.1: no chores left -/

theorem PB_resid0 (lab : List ℕ) : PB (m := m) lab (resid (VM v) lab (asg0 (VM v))) = Ps lab := by
  rw [← residual_eq v hn lab _ (asgOK0 v hn lab), stOf0 v hn lab]; rfl

theorem caseII1_ok {solve : Solver} (hS : SolveSpec solve) (lab : List ℕ) (hI : Inv1 v lab)
    (hmin : ∀ S ∈ Ps (m := m) lab, Bundles.GoodMinimal (Mo v) S) (hz : Zs (m := m) lab = ∅) :
    ∃ X : Fin n → Finset (Fin m), Parts (univ : Finset (Fin m)) X ∧ Efficient (Mo v) X ∧ Accept (Mo v) X ∧
      ∀ g : Fin m, ∃ i : Fin n, lg (packOwn solve (VM v) lab (resid (VM v) lab (asg0 (VM v)))) g = i + 1 ∧ g ∈ X i := by
  have h := pack_res v hn hS lab (asg0 (VM v)) hI
  rw [PB_resid0 v hn] at h
  have hreg : (Ps (m := m) lab).biUnion id = univ := by
    rw [← region_univ lab hI.1, region, hz, Finset.empty_union]
  have hpart := h.1
  rw [hreg] at hpart
  refine ⟨_, hpart, h.2.1, accept_of_pack v hn h hmin, fun g => ?_⟩
  obtain ⟨i, hi⟩ := hpart.2.2 g (Finset.mem_univ g)
  refine ⟨i, ?_, hi⟩
  simp only [newB, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact hi.2

/-! ### Case II.2: Algorithm 7 then packing -/

theorem caseII2_ok {solve : Solver} (hS : SolveSpec solve) (lab : List ℕ) (hI : Inv1 v lab)
    (hLeg : Legal (Mo v) (Zs (m := m) lab) (Ps lab))
    (hmin : ∀ S ∈ Ps (m := m) lab, Bundles.GoodMinimal (Mo v) S)
    (hk : rC (VM v) lab ≤ n) (hk0 : 0 < rC (VM v) lab) :
    ∃ X : Fin n → Finset (Fin m), Parts (univ : Finset (Fin m)) X ∧ Efficient (Mo v) X ∧ Accept (Mo v) X ∧
      ∀ g : Fin m, ∃ i : Fin n, lg (out2 solve (VM v) lab) g = i ∧ g ∈ X i := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨F, hFs, hout, hA⟩ := a7_output v hn hS lab hI.1 hk hk0
  set A := a7Loop solve (VM v) lab with hAdef
  set Y := newB (n := n) (asg0 (VM v)) (packOwn solve (VM v) lab (resid (VM v) lab A)) with hY
  have hy := pack_res v hn hS lab A hI
  rw [← residual_eq v hn lab A hA] at hy
  have hc : Function.Injective (DIn v hn lab).chore := by
    intro q q' e
    have e' := congrArg Fin.val e
    exact Fin.ext (zsL_inj v hn lab q q' q.2 q'.2 e')
  have hz : Finset.univ.image (DIn v hn lab).chore = Zs (m := m) lab := by
    ext g
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, rfl⟩
      unfold Zs; rw [mem_blk]; exact (zsL_get v hn lab q q.2).2
    · intro hg
      unfold Zs at hg; rw [mem_blk] at hg
      obtain ⟨t, ht, e⟩ := zsL_surj v hn lab g hg
      exact ⟨⟨t, ht⟩, Fin.ext e⟩
  obtain ⟨X, hX1, hX2, hpart, heff, hacc⟩ :=
    joinSmallY (Mo v) (DIn v hn lab) hc hz hLeg hmin (stOf v hn lab A) F hout Y hy
  have hreg : region (Zs (m := m) lab) (DIn v hn lab).P = univ := region_univ lab hI.1
  rw [hreg] at hpart
  refine ⟨X, hpart, heff, hacc, fun g => ?_⟩
  have hlg : lg (out2 solve (VM v) lab) g =
      if lg lab g = 0 then
        (fSol solve (VM v) lab A (best solve (VM v) lab A).1 (best solve (VM v) lab A).2).getD
          ((zsL (VM v) lab).idxOf (g : ℕ)) 0
      else if 0 < lg A g then
        (fSol solve (VM v) lab A (best solve (VM v) lab A).1 (best solve (VM v) lab A).2).getD (lg A g - 1) 0
      else lg (packOwn solve (VM v) lab (resid (VM v) lab A)) g - 1 := by
    rw [out2, lg_rmap _ _ (by rw [mI_VM v hn]; exact g.2)]
  rw [hlg]
  by_cases h0 : lg lab g = 0
  · rw [if_pos h0]
    have hmem : (g : ℕ) ∈ zsL (VM v) lab := (mem_zsL v hn lab g).mpr ⟨g.2, h0⟩
    have ht : (zsL (VM v) lab).idxOf (g : ℕ) < rC (VM v) lab := List.idxOf_lt_length_iff.mpr hmem
    let q : Fin (rC (VM v) lab) := ⟨_, ht⟩
    have hq : chQ v hn lab q = g := by
      apply Fin.ext
      simp only [chQ, q]
      rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_idxOf ht
    refine ⟨F.recipient q, hFs q, ?_⟩
    rw [hX1 q, mem_bundle v hn lab A hI.1 hA q g]
    left; exact hq.symm
  · rw [if_neg h0]
    by_cases hp : 0 < lg A g
    · rw [if_pos hp]
      have hle := hA.2.1 g
      let q : Fin (rC (VM v) lab) := ⟨lg A g - 1, by omega⟩
      refine ⟨F.recipient q, hFs q, ?_⟩
      rw [hX1 q, mem_bundle v hn lab A hI.1 hA q g]
      right; exact ⟨by omega, by simp only [q]; omega⟩
    · rw [if_neg hp]
      have hA0 : lg A g = 0 := by omega
      -- the block of `g` is residual
      have hres : lg lab g ∈ resid (VM v) lab A := by
        rw [mem_resid v hn]
        refine ⟨⟨by omega, hI.1.2 g⟩, blk_ne_of lab g, fun g' hg' => ?_⟩
        rw [hA.2.2 g' g hg' (by omega)]; exact hA0
      have hgU : g ∈ ((stOf v hn lab A).residual).biUnion id := by
        rw [residual_eq v hn lab A hA, Finset.mem_biUnion]
        exact ⟨blk lab (lg lab g), (mem_PB lab _ _).mpr ⟨_, hres, rfl⟩, by simp [mem_blk]⟩
      obtain ⟨i, hi⟩ := hy.1.2.2 g hgU
      have hi' := hi
      simp only [hY, newB, Finset.mem_filter, Finset.mem_univ, true_and] at hi'
      refine ⟨i, by rw [hi'.2]; rfl, ?_⟩
      obtain ⟨j, hj⟩ := hpart.2.2 g (Finset.mem_univ g)
      by_cases hm : ∃ q, F.recipient q = j
      · obtain ⟨q, rfl⟩ := hm
        rw [hX1 q, mem_bundle v hn lab A hI.1 hA q g] at hj
        exfalso
        rcases hj with e | ⟨_, e⟩
        · have := (zsL_get v hn lab q q.2).2
          rw [show ((zsL (VM v) lab).getD q 0) = (g : ℕ) from congrArg Fin.val e.symm] at this
          exact h0 this
        · omega
      · rw [hX2 j hm] at hj
        by_cases e : i = j
        · rw [e, hX2 j hm]; exact hj
        · exact absurd (Finset.disjoint_left.mp (hy.1.2.1 i j e) hi hj) id

/-! ### Correctness of the whole algorithm -/

theorem isCaseI_iff : isCaseI (VM v) = true ↔
    (n ≤ (Zs (m := m) (lab3 (VM v))).card ∨ Ps (m := m) (lab3 (VM v)) = ∅) := by
  have h1 : (zsL (VM v) (lab3 (VM v))).length = (Zs (m := m) (lab3 (VM v))).card := zsL_len v hn _
  have h2 : (labs (VM v)).all (fun b => decide (cL (VM v) (lab3 (VM v)) b = 0)) = true ↔
      Ps (m := m) (lab3 (VM v)) = ∅ := by
    rw [List.all_eq_true]
    simp only [decide_eq_true_eq, mem_labs v hn, cL_VM v hn, Finset.card_eq_zero]
    constructor
    · intro h
      rw [Finset.eq_empty_iff_forall_notMem]
      intro S hS
      obtain ⟨b, hb, hne, rfl⟩ := (mem_Ps _ S).mp hS
      rw [h b hb] at hne; simp at hne
    · intro h b hb
      by_contra hne
      have : blk (m := m) (lab3 (VM v)) b ∈ Ps (m := m) (lab3 (VM v)) :=
        (mem_Ps _ _).mpr ⟨b, hb, Finset.nonempty_iff_ne_empty.mpr hne, rfl⟩
      rw [h] at this; simp at this
  rw [isCaseI, Bool.or_eq_true, decide_eq_true_eq, h2, nA_VM, h1]

theorem algV_correct {solve : Solver} (hS : SolveSpec solve) :
    ∃ A : Allocation (Fin n) (Fin m), algV solve (VM v) = List.ofFn (fun g => (A.owner g : ℕ)) ∧
      Fairness.EF1 (Mo v) A ∧ Fairness.EnvyFreeable (Mo v) A := by
  have hlen : ∀ f : ℕ → ℕ, ((List.range (mI (VM v))).map f).length = m := fun f => by simp [mI_VM v hn]
  by_cases hc : isCaseI (VM v) = true
  · rw [algV, if_pos hc]
    obtain ⟨X, hP, he, ha, hg⟩ := caseI_ok v hn hS ((isCaseI_iff v hn).mp hc)
    exact out_ok v hn X hP he ha _ (hlen _) hg
  · rw [algV, if_neg hc]
    have hc' := mt (isCaseI_iff v hn).mpr hc
    push Not at hc'
    obtain ⟨hI, hsub, -, -⟩ := labF_spec v hn
    have hZ : (Zs (m := m) (labF (VM v))).card < n :=
      (Finset.card_le_card hsub).trans_lt hc'.1
    have hrc : rC (VM v) (labF (VM v)) = (Zs (m := m) (labF (VM v))).card := zsL_len v hn _
    by_cases hz : (zsL (VM v) (labF (VM v))).length = 0
    · rw [if_pos hz]
      have hz' : Zs (m := m) (labF (VM v)) = ∅ := by
        rw [← Finset.card_eq_zero, ← hrc]; exact hz
      obtain ⟨X, hP, he, ha, hg⟩ := caseII1_ok v hn hS (labF (VM v)) hI (labF_min v hn) hz'
      refine out_ok v hn X hP he ha _ (hlen _) fun g => ?_
      obtain ⟨i, hi, hX⟩ := hg g
      refine ⟨i, ?_, hX⟩
      rw [outII1, lg_rmap _ _ (by rw [mI_VM v hn]; exact g.2), hi]; rfl
    · rw [if_neg hz]
      obtain ⟨X, hP, he, ha, hg⟩ := caseII2_ok v hn hS (labF (VM v)) hI (labF_legal v hn) (labF_min v hn)
        (by rw [hrc]; omega) (by unfold rC; omega)
      exact out_ok v hn X hP he ha _ (hlen _) hg

end

end MixedEFM.PolyAlg


-- ===== AlgPoly1 =====
open Turing.MultiTapeTM
namespace MixedEFM.PolyAlg

abbrev eV := encList (encList Encoding.encRat)
abbrev eL := encList encUnary

theorem val_poly : ComputableInPolyTime (fun p : Mat × ℕ × ℕ => val p.1 p.2.1 p.2.2)
    (encPair eV (encPair encUnary encUnary)) Encoding.encRat := by
  unfold val; fun_prop

theorem lg_poly : ComputableInPolyTime (fun p : List ℕ × ℕ => lg p.1 p.2) (encPair eL encUnary) encUnary := by
  unfold lg; fun_prop

theorem mI_poly : ComputableInPolyTime mI eV encUnary := by unfold mI; fun_prop
theorem nA_poly : ComputableInPolyTime nA eV encUnary := by unfold nA; fun_prop

theorem uL_poly : ComputableInPolyTime (fun p : (Mat × List ℕ) × ℕ × ℕ => uL p.1.1 p.1.2 p.2.1 p.2.2)
    (encPair (encPair eV eL) (encPair encUnary encUnary)) Encoding.encRat := by
  have := val_poly; have := lg_poly; have := mI_poly
  unfold uL; fun_prop

end MixedEFM.PolyAlg


-- ===== PolyTest =====

open Turing.MultiTapeTM
open MixedEFM.Alg (rowQ)

namespace MixedEFM.PolyAlg

section helpers
variable {γ α β : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}

@[fun_prop] theorem filterI {test : γ → α → Bool} {list : γ → List α}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (htest : ComputableInPolyTime (fun p : γ × α => test p.1 p.2) (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x => (list x).filter (test x)) encIn (encList encA) :=
  (ComputableTidilyInPolyTime.filterWithInput hlist.tidy htest.tidy).computableInPolyTime

@[fun_prop] theorem allI {test : γ → α → Bool} {list : γ → List α}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (htest : ComputableInPolyTime (fun p : γ × α => test p.1 p.2) (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x => (list x).all (test x)) encIn encBool :=
  (ComputableTidilyInPolyTime.allWithInput hlist.tidy htest.tidy).computableInPolyTime

@[fun_prop] theorem anyI {test : γ → α → Bool} {list : γ → List α}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (htest : ComputableInPolyTime (fun p : γ × α => test p.1 p.2) (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x => (list x).any (test x)) encIn encBool :=
  (ComputableTidilyInPolyTime.anyWithInput hlist.tidy htest.tidy).computableInPolyTime

@[fun_prop] theorem flatMapI {f : γ → α → List β} {list : γ → List α}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hf : ComputableInPolyTime (fun p : γ × α => f p.1 p.2) (encPair encIn encA) (encList encB)) :
    ComputableInPolyTime (fun x => (list x).flatMap (f x)) encIn (encList encB) :=
  (ComputableTidilyInPolyTime.flatMapWithInput hlist.tidy hf.tidy).computableInPolyTime

end helpers

section comp
variable {α : Type} {enc : α ↪ List Bool}

@[fun_prop] theorem val' {V : α → Mat} {i g : α → ℕ} (hV : ComputableInPolyTime V enc eV)
    (hi : ComputableInPolyTime i enc encUnary) (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun x => val (V x) (i x) (g x)) enc Encoding.encRat :=
  val_poly.comp (g := fun x => (V x, i x, g x)) (hV.prod (hi.prod hg))

@[fun_prop] theorem lg' {l : α → List ℕ} {g : α → ℕ} (hl : ComputableInPolyTime l enc eL)
    (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun x => lg (l x) (g x)) enc encUnary :=
  lg_poly.comp (g := fun x => (l x, g x)) (hl.prod hg)

@[fun_prop] theorem mI' {V : α → Mat} (hV : ComputableInPolyTime V enc eV) :
    ComputableInPolyTime (fun x => mI (V x)) enc encUnary := mI_poly.comp hV

@[fun_prop] theorem nA' {V : α → Mat} (hV : ComputableInPolyTime V enc eV) :
    ComputableInPolyTime (fun x => nA (V x)) enc encUnary := nA_poly.comp hV

@[fun_prop] theorem uL' {V : α → Mat} {l : α → List ℕ} {i b : α → ℕ} (hV : ComputableInPolyTime V enc eV)
    (hl : ComputableInPolyTime l enc eL) (hi : ComputableInPolyTime i enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => uL (V x) (l x) (i x) (b x)) enc Encoding.encRat :=
  uL_poly.comp (g := fun x => ((V x, l x), i x, b x)) ((hV.prod hl).prod (hi.prod hb))

end comp

theorem cL_poly : ComputableInPolyTime (fun p : (Mat × List ℕ) × ℕ => cL p.1.1 p.1.2 p.2)
    (encPair (encPair eV eL) encUnary) encUnary := by
  have := lg_poly; have := mI_poly
  unfold cL; fun_prop

theorem labs_poly : ComputableInPolyTime labs eV eL := by
  have := mI_poly; unfold labs; fun_prop

@[fun_prop] theorem cL' {α : Type} {enc : α ↪ List Bool} {V : α → Mat} {l : α → List ℕ} {b : α → ℕ}
    (hV : ComputableInPolyTime V enc eV) (hl : ComputableInPolyTime l enc eL)
    (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => cL (V x) (l x) (b x)) enc encUnary := cL_poly.comp (g := fun x => ((V x, l x), b x)) ((hV.prod hl).prod hb)

@[fun_prop] theorem labs' {α : Type} {enc : α ↪ List Bool} {V : α → Mat}
    (hV : ComputableInPolyTime V enc eV) : ComputableInPolyTime (fun x => labs (V x)) enc eL := labs_poly.comp hV

theorem nnL_poly : ComputableInPolyTime (fun p : (Mat × List ℕ) × ℕ => nnL p.1.1 p.1.2 p.2)
    (encPair (encPair eV eL) encUnary) eL := by
  unfold nnL; fun_prop

section comp2
variable {α : Type} {enc : α ↪ List Bool}

@[fun_prop] theorem nnL' {V : α → Mat} {l : α → List ℕ} {i : α → ℕ}
    (hV : ComputableInPolyTime V enc eV) (hl : ComputableInPolyTime l enc eL)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => nnL (V x) (l x) (i x)) enc eL :=
  nnL_poly.comp (g := fun x => ((V x, l x), i x)) ((hV.prod hl).prod hi)

end comp2

theorem lab0_poly : ComputableInPolyTime lab0 eV eL := by unfold lab0; fun_prop

theorem relabel_poly : ComputableInPolyTime (fun p : List ℕ × ℕ × ℕ => relabel p.1 p.2.1 p.2.2)
    (encPair eL (encPair encUnary encUnary)) eL := by unfold relabel; fun_prop

@[fun_prop] theorem relabel' {α : Type} {enc : α ↪ List Bool} {l : α → List ℕ} {a b : α → ℕ}
    (hl : ComputableInPolyTime l enc eL) (ha : ComputableInPolyTime a enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => relabel (l x) (a x) (b x)) enc eL :=
  relabel_poly.comp (g := fun x => (l x, a x, b x)) (hl.prod (ha.prod hb))

theorem mergeStep_poly : ComputableInPolyTime (fun p : Mat × List ℕ => mergeStep p.1 p.2) (encPair eV eL) eL := by
  unfold mergeStep; fun_prop

abbrev eP := encList (encPair encUnary encUnary)

theorem absPairs_poly : ComputableInPolyTime (fun p : Mat × List ℕ => absPairs p.1 p.2) (encPair eV eL) eP := by
  unfold absPairs; fun_prop

@[fun_prop] theorem absPairs' {α : Type} {enc : α ↪ List Bool} {V : α → Mat} {l : α → List ℕ}
    (hV : ComputableInPolyTime V enc eV) (hl : ComputableInPolyTime l enc eL) :
    ComputableInPolyTime (fun x => absPairs (V x) (l x)) enc eP :=
  absPairs_poly.comp (g := fun x => (V x, l x)) (hV.prod hl)

theorem setAt_poly : ComputableInPolyTime (fun p : List ℕ × ℕ × ℕ × ℕ => setAt p.1 p.2.1 p.2.2.1 p.2.2.2)
    (encPair eL (encPair encUnary (encPair encUnary encUnary))) eL := by unfold setAt; fun_prop

@[fun_prop] theorem setAt' {α : Type} {enc : α ↪ List Bool} {l : α → List ℕ} {m c b : α → ℕ}
    (hl : ComputableInPolyTime l enc eL) (hm : ComputableInPolyTime m enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => setAt (l x) (m x) (c x) (b x)) enc eL :=
  setAt_poly.comp (g := fun x => (l x, m x, c x, b x)) (hl.prod (hm.prod (hc.prod hb)))

theorem absStep_poly : ComputableInPolyTime (fun p : Mat × List ℕ => absStep p.1 p.2) (encPair eV eL) eL := by
  unfold absStep; fun_prop

/-! ### local search -/

theorem nnSum_poly : ComputableInPolyTime (fun p : (Mat × List ℕ) × ℕ => nnSum p.1.1 p.1.2 p.2)
    (encPair (encPair eV eL) encUnary) Encoding.encRat := by unfold nnSum; fun_prop

@[fun_prop] theorem nnSum' {α : Type} {enc : α ↪ List Bool} {V : α → Mat} {l : α → List ℕ} {i : α → ℕ}
    (hV : ComputableInPolyTime V enc eV) (hl : ComputableInPolyTime l enc eL)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => nnSum (V x) (l x) (i x)) enc Encoding.encRat :=
  nnSum_poly.comp (g := fun x => ((V x, l x), i x)) ((hV.prod hl).prod hi)

theorem pairsL_poly : ComputableInPolyTime pairsL eV eP := by unfold pairsL; fun_prop

@[fun_prop] theorem pairsL' {α : Type} {enc : α ↪ List Bool} {V : α → Mat}
    (hV : ComputableInPolyTime V enc eV) : ComputableInPolyTime (fun x => pairsL (V x)) enc eP :=
  pairsL_poly.comp hV

theorem legV_poly : ComputableInPolyTime (fun p : Mat × List ℕ => legV p.1 p.2) (encPair eV eL) eP := by
  unfold legV; fun_prop

theorem gmV_poly : ComputableInPolyTime (fun p : Mat × List ℕ => gmV p.1 p.2) (encPair eV eL) eP := by
  unfold gmV; fun_prop

theorem fresh_poly : ComputableInPolyTime (fun p : Mat × List ℕ => fresh p.1 p.2) (encPair eV eL) encUnary := by
  unfold fresh; fun_prop

section comp3
variable {α : Type} {enc : α ↪ List Bool} {V : α → Mat} {l : α → List ℕ}
@[fun_prop] theorem legV' (hV : ComputableInPolyTime V enc eV) (hl : ComputableInPolyTime l enc eL) :
    ComputableInPolyTime (fun x => legV (V x) (l x)) enc eP := legV_poly.comp (g := fun x => (V x, l x)) (hV.prod hl)
@[fun_prop] theorem gmV' (hV : ComputableInPolyTime V enc eV) (hl : ComputableInPolyTime l enc eL) :
    ComputableInPolyTime (fun x => gmV (V x) (l x)) enc eP := gmV_poly.comp (g := fun x => (V x, l x)) (hV.prod hl)
@[fun_prop] theorem fresh' (hV : ComputableInPolyTime V enc eV) (hl : ComputableInPolyTime l enc eL) :
    ComputableInPolyTime (fun x => fresh (V x) (l x)) enc encUnary :=
  fresh_poly.comp (g := fun x => (V x, l x)) (hV.prod hl)
end comp3

theorem mergeAt_poly : ComputableInPolyTime (fun p : (Mat × List ℕ) × ℕ × ℕ => mergeAt p.1.1 p.1.2 p.2.1 p.2.2)
    (encPair (encPair eV eL) (encPair encUnary encUnary)) eL := by unfold mergeAt; fun_prop

@[fun_prop] theorem mergeAt' {α : Type} {enc : α ↪ List Bool} {V : α → Mat} {l : α → List ℕ} {c i : α → ℕ}
    (hV : ComputableInPolyTime V enc eV) (hl : ComputableInPolyTime l enc eL)
    (hc : ComputableInPolyTime c enc encUnary) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => mergeAt (V x) (l x) (c x) (i x)) enc eL :=
  mergeAt_poly.comp (g := fun x => ((V x, l x), c x, i x)) ((hV.prod hl).prod (hc.prod hi))

theorem lsStep_poly : ComputableInPolyTime (fun p : Mat × List ℕ => lsStep p.1 p.2) (encPair eV eL) eL := by
  unfold lsStep; fun_prop

/-! ### rows (Case I) -/

abbrev eM := encList (encList (encPair (encOption Encoding.encRat) encUnary))

@[fun_prop] theorem mod' {α : Type} {enc : α ↪ List Bool} {a b : α → ℕ}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => a x % b x) enc encUnary :=
  ComputableInPolyTime.unary_mod.comp (g := fun x => (a x, b x)) (ha.prod hb)

theorem rowQ_eq (n z : ℕ) : rowQ n z = if z ≤ n then z else if z % n = 0 then n else z % n := by
  unfold rowQ; simp only [Nat.dvd_iff_mod_eq_zero]

theorem rowQ_poly : ComputableInPolyTime (fun p : ℕ × ℕ => rowQ p.1 p.2) (encPair encUnary encUnary) encUnary := by
  simp only [rowQ_eq]; fun_prop

section comp4
variable {α : Type} {enc : α ↪ List Bool} {V : α → Mat} {l : α → List ℕ}

@[fun_prop] theorem rowQ' {a b : α → ℕ} (ha : ComputableInPolyTime a enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) : ComputableInPolyTime (fun x => rowQ (a x) (b x)) enc encUnary :=
  rowQ_poly.comp (g := fun x => (a x, b x)) (ha.prod hb)

theorem zsL_poly : ComputableInPolyTime (fun p : Mat × List ℕ => zsL p.1 p.2) (encPair eV eL) eL := by
  unfold zsL; fun_prop

@[fun_prop] theorem zsL' (hV : ComputableInPolyTime V enc eV) (hl : ComputableInPolyTime l enc eL) :
    ComputableInPolyTime (fun x => zsL (V x) (l x)) enc eL := zsL_poly.comp (g := fun x => (V x, l x)) (hV.prod hl)

@[fun_prop] theorem rC' (hV : ComputableInPolyTime V enc eV) (hl : ComputableInPolyTime l enc eL) :
    ComputableInPolyTime (fun x => rC (V x) (l x)) enc encUnary := by unfold rC; fun_prop

@[fun_prop] theorem rQ' (hV : ComputableInPolyTime V enc eV) (hl : ComputableInPolyTime l enc eL) :
    ComputableInPolyTime (fun x => rQ (V x) (l x)) enc encUnary := by unfold rQ; fun_prop

@[fun_prop] theorem rowN' (hV : ComputableInPolyTime V enc eV) (hl : ComputableInPolyTime l enc eL) :
    ComputableInPolyTime (fun x => rowN (V x) (l x)) enc encUnary := by unfold rowN; fun_prop

theorem rowEnt_poly : ComputableInPolyTime (fun p : (Mat × List ℕ) × ℕ × ℕ => rowEnt p.1.1 p.1.2 p.2.1 p.2.2)
    (encPair (encPair eV eL) (encPair encUnary encUnary)) (encPair (encOption Encoding.encRat) encUnary) := by
  unfold rowEnt; fun_prop

@[fun_prop] theorem rowEnt' {r c : α → ℕ} (hV : ComputableInPolyTime V enc eV) (hl : ComputableInPolyTime l enc eL)
    (hr : ComputableInPolyTime r enc encUnary) (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun x => rowEnt (V x) (l x) (r x) (c x)) enc (encPair (encOption Encoding.encRat) encUnary) :=
  rowEnt_poly.comp (g := fun x => ((V x, l x), r x, c x)) ((hV.prod hl).prod (hr.prod hc))

theorem rowMat_poly : ComputableInPolyTime (fun p : Mat × List ℕ => gmat (rowN p.1 p.2) (rowEnt p.1 p.2))
    (encPair eV eL) eM := by
  unfold gmat; fun_prop

end comp4

theorem labR_poly : ComputableInPolyTime (fun p : Mat × List ℕ × List ℕ => labR p.1 p.2.1 p.2.2)
    (encPair eV (encPair eL eL)) eL := by unfold labR; fun_prop

@[fun_prop] theorem labR' {α : Type} {enc : α ↪ List Bool} {V : α → Mat} {l o : α → List ℕ}
    (hV : ComputableInPolyTime V enc eV) (hl : ComputableInPolyTime l enc eL) (ho : ComputableInPolyTime o enc eL) :
    ComputableInPolyTime (fun x => labR (V x) (l x) (o x)) enc eL :=
  labR_poly.comp (g := fun x => (V x, l x, o x)) (hV.prod (hl.prod ho))

theorem rowPick_poly : ComputableInPolyTime (fun p : (Mat × List ℕ) × List ℕ × ℕ => rowPick p.1.1 p.1.2 p.2.1 p.2.2)
    (encPair (encPair eV eL) (encPair eL encUnary)) encUnary := by unfold rowPick; fun_prop

@[fun_prop] theorem rowPick' {α : Type} {enc : α ↪ List Bool} {V : α → Mat} {R s : α → List ℕ} {g : α → ℕ}
    (hV : ComputableInPolyTime V enc eV) (hR : ComputableInPolyTime R enc eL) (hs : ComputableInPolyTime s enc eL)
    (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun x => rowPick (V x) (R x) (s x) (g x)) enc encUnary :=
  rowPick_poly.comp (g := fun x => ((V x, R x), s x, g x)) ((hV.prod hR).prod (hs.prod hg))

/-! ### packing and Algorithm 7 (solver-free parts) -/

theorem packEnt_poly : ComputableInPolyTime
    (fun p : (Mat × List ℕ × List ℕ) × ℕ × ℕ => packEnt p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
    (encPair (encPair eV (encPair eL eL)) (encPair encUnary encUnary)) (encPair (encOption Encoding.encRat) encUnary) := by
  unfold packEnt; fun_prop

@[fun_prop] theorem packEnt' {α : Type} {enc : α ↪ List Bool} {V : α → Mat} {l b : α → List ℕ} {r c : α → ℕ}
    (hV : ComputableInPolyTime V enc eV) (hl : ComputableInPolyTime l enc eL) (hb : ComputableInPolyTime b enc eL)
    (hr : ComputableInPolyTime r enc encUnary) (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun x => packEnt (V x) (l x) (b x) (r x) (c x)) enc (encPair (encOption Encoding.encRat) encUnary) :=
  packEnt_poly.comp (g := fun x => ((V x, l x, b x), r x, c x)) ((hV.prod (hl.prod hb)).prod (hr.prod hc))

theorem packMat_poly : ComputableInPolyTime (fun p : Mat × List ℕ × List ℕ => gmat (packN p.1 p.2.2) (packEnt p.1 p.2.1 p.2.2))
    (encPair eV (encPair eL eL)) eM := by
  unfold gmat packN; fun_prop

theorem remB_poly : ComputableInPolyTime (fun p : (Mat × List ℕ) × List ℕ × List ℕ => remB p.1.1 p.1.2 p.2.1 p.2.2)
    (encPair (encPair eV eL) (encPair eL eL)) eL := by unfold remB; fun_prop

@[fun_prop] theorem remB' {α : Type} {enc : α ↪ List Bool} {V : α → Mat} {l b o : α → List ℕ}
    (hV : ComputableInPolyTime V enc eV) (hl : ComputableInPolyTime l enc eL) (hb : ComputableInPolyTime b enc eL)
    (ho : ComputableInPolyTime o enc eL) :
    ComputableInPolyTime (fun x => remB (V x) (l x) (b x) (o x)) enc eL :=
  remB_poly.comp (g := fun x => ((V x, l x), b x, o x)) ((hV.prod hl).prod (hb.prod ho))

theorem pickA_poly : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ × ℕ => pickA p.1.1 p.1.2 p.2.1 p.2.2)
    (encPair (encPair eL eL) (encPair encUnary encUnary)) encUnary := by unfold pickA; fun_prop

@[fun_prop] theorem pickA' {α : Type} {enc : α ↪ List Bool} {s r : α → List ℕ} {n b : α → ℕ}
    (hs : ComputableInPolyTime s enc eL) (hr : ComputableInPolyTime r enc eL)
    (hn : ComputableInPolyTime n enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => pickA (s x) (r x) (n x) (b x)) enc encUnary :=
  pickA_poly.comp (g := fun x => ((s x, r x), n x, b x)) ((hs.prod hr).prod (hn.prod hb))

theorem wQ_poly : ComputableInPolyTime (fun p : (Mat × List ℕ × List ℕ) × ℕ × ℕ => wQ p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
    (encPair (encPair eV (encPair eL eL)) (encPair encUnary encUnary)) Encoding.encRat := by unfold wQ; fun_prop

@[fun_prop] theorem wQ' {α : Type} {enc : α ↪ List Bool} {V : α → Mat} {l b : α → List ℕ} {r c : α → ℕ}
    (hV : ComputableInPolyTime V enc eV) (hl : ComputableInPolyTime l enc eL) (hb : ComputableInPolyTime b enc eL)
    (hr : ComputableInPolyTime r enc encUnary) (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun x => wQ (V x) (l x) (b x) (r x) (c x)) enc Encoding.encRat :=
  wQ_poly.comp (g := fun x => ((V x, l x, b x), r x, c x)) ((hV.prod (hl.prod hb)).prod (hr.prod hc))

theorem resid_poly : ComputableInPolyTime (fun p : Mat × List ℕ × List ℕ => resid p.1 p.2.1 p.2.2)
    (encPair eV (encPair eL eL)) eL := by unfold resid; fun_prop

@[fun_prop] theorem resid' {α : Type} {enc : α ↪ List Bool} {V : α → Mat} {l b : α → List ℕ}
    (hV : ComputableInPolyTime V enc eV) (hl : ComputableInPolyTime l enc eL) (hb : ComputableInPolyTime b enc eL) :
    ComputableInPolyTime (fun x => resid (V x) (l x) (b x)) enc eL :=
  resid_poly.comp (g := fun x => (V x, l x, b x)) (hV.prod (hl.prod hb))

theorem rp_poly : ComputableInPolyTime (fun p : (Mat × List ℕ × List ℕ) × ℕ => rp p.1.1 p.1.2.1 p.1.2.2 p.2)
    (encPair (encPair eV (encPair eL eL)) encUnary) eL := by unfold rp; fun_prop

@[fun_prop] theorem rp' {α : Type} {enc : α ↪ List Bool} {V : α → Mat} {l b : α → List ℕ} {a : α → ℕ}
    (hV : ComputableInPolyTime V enc eV) (hl : ComputableInPolyTime l enc eL) (hb : ComputableInPolyTime b enc eL)
    (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun x => rp (V x) (l x) (b x) (a x)) enc eL :=
  rp_poly.comp (g := fun x => ((V x, l x, b x), a x)) ((hV.prod (hl.prod hb)).prod ha)

@[fun_prop] theorem rv' {α : Type} {enc : α ↪ List Bool} {V : α → Mat} {l b : α → List ℕ} {a : α → ℕ}
    (hV : ComputableInPolyTime V enc eV) (hl : ComputableInPolyTime l enc eL) (hb : ComputableInPolyTime b enc eL)
    (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun x => rv (V x) (l x) (b x) (a x)) enc Encoding.encRat := by unfold rv; fun_prop

theorem fEnt_poly : ComputableInPolyTime (fun p : ((Mat × List ℕ × List ℕ) × ℕ × ℕ) × ℕ × ℕ =>
      forcedEnt (zsL p.1.1.1 p.1.1.2.1).length (fun c r => wQ p.1.1.1 p.1.1.2.1 p.1.1.2.2 c r) p.1.2.1 p.1.2.2 p.2.1 p.2.2)
    (encPair (encPair (encPair eV (encPair eL eL)) (encPair encUnary encUnary)) (encPair encUnary encUnary))
    (encPair (encOption Encoding.encRat) encUnary) := by
  simp only [forcedEnt]; fun_prop

@[fun_prop] theorem fEnt' {α : Type} {enc : α ↪ List Bool} {V : α → Mat} {l b : α → List ℕ} {q a r c : α → ℕ}
    (hV : ComputableInPolyTime V enc eV) (hl : ComputableInPolyTime l enc eL) (hb : ComputableInPolyTime b enc eL)
    (hq : ComputableInPolyTime q enc encUnary) (ha : ComputableInPolyTime a enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary) (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun x => forcedEnt (zsL (V x) (l x)).length (fun c r => wQ (V x) (l x) (b x) c r)
      (q x) (a x) (r x) (c x)) enc (encPair (encOption Encoding.encRat) encUnary) :=
  fEnt_poly.comp (g := fun x => (((V x, l x, b x), q x, a x), r x, c x))
    (((hV.prod (hl.prod hb)).prod (hq.prod ha)).prod (hr.prod hc))

theorem fMat_poly : ComputableInPolyTime (fun p : (Mat × List ℕ × List ℕ) × ℕ × ℕ =>
      gmat (nA p.1.1) (forcedEnt (zsL p.1.1 p.1.2.1).length (fun c r => wQ p.1.1 p.1.2.1 p.1.2.2 c r) p.2.1 p.2.2))
    (encPair (encPair eV (encPair eL eL)) (encPair encUnary encUnary)) eM := by
  unfold gmat; fun_prop

theorem prs_poly : ComputableInPolyTime (fun p : Mat × List ℕ => prs p.1 p.2) (encPair eV eL) eP := by
  unfold prs; fun_prop

@[fun_prop] theorem prs' {α : Type} {enc : α ↪ List Bool} {V : α → Mat} {l : α → List ℕ}
    (hV : ComputableInPolyTime V enc eV) (hl : ComputableInPolyTime l enc eL) :
    ComputableInPolyTime (fun x => prs (V x) (l x)) enc eP := prs_poly.comp (g := fun x => (V x, l x)) (hV.prod hl)

theorem lexLe_poly : ComputableInPolyTime (fun p : (ℚ × ℕ) × (ℚ × ℕ) => lexLe p.1 p.2)
    (encPair (encPair Encoding.encRat encUnary) (encPair Encoding.encRat encUnary)) encBool := by
  unfold lexLe; fun_prop

@[fun_prop] theorem lexLe' {α : Type} {enc : α ↪ List Bool} {a b : α → ℚ × ℕ}
    (ha : ComputableInPolyTime a enc (encPair Encoding.encRat encUnary))
    (hb : ComputableInPolyTime b enc (encPair Encoding.encRat encUnary)) :
    ComputableInPolyTime (fun x => lexLe (a x) (b x)) enc encBool := lexLe_poly.comp (g := fun x => (a x, b x)) (ha.prod hb)

section solver
variable (solve : List (List (Option ℚ × ℕ)) → List ℕ) (hsolve : ComputableInPolyTime solve eM eL)
include hsolve

theorem rowSol_poly : ComputableInPolyTime (fun p : Mat × List ℕ => rowSol solve p.1 p.2) (encPair eV eL) eL := by
  exact hsolve.comp rowMat_poly

@[fun_prop] theorem rowSol' {α : Type} {enc : α ↪ List Bool} {V : α → Mat} {l : α → List ℕ}
    (hV : ComputableInPolyTime V enc eV) (hl : ComputableInPolyTime l enc eL) :
    ComputableInPolyTime (fun x => rowSol solve (V x) (l x)) enc eL :=
  (rowSol_poly solve hsolve).comp (g := fun x => (V x, l x)) (hV.prod hl)

theorem rowsRound_poly : ComputableInPolyTime (fun p : (Mat × List ℕ) × List ℕ => rowsRound solve p.1.1 p.1.2 p.2)
    (encPair (encPair eV eL) eL) eL := by
  unfold rowsRound; fun_prop

theorem packSol_poly : ComputableInPolyTime (fun p : Mat × List ℕ × List ℕ => packSol solve p.1 p.2.1 p.2.2)
    (encPair eV (encPair eL eL)) eL := hsolve.comp packMat_poly

@[fun_prop] theorem packSol' {α : Type} {enc : α ↪ List Bool} {V : α → Mat} {l b : α → List ℕ}
    (hV : ComputableInPolyTime V enc eV) (hl : ComputableInPolyTime l enc eL) (hb : ComputableInPolyTime b enc eL) :
    ComputableInPolyTime (fun x => packSol solve (V x) (l x) (b x)) enc eL :=
  (packSol_poly solve hsolve).comp (g := fun x => (V x, l x, b x)) (hV.prod (hl.prod hb))

theorem packRound_poly : ComputableInPolyTime (fun p : (Mat × List ℕ × List ℕ) × List ℕ => packRound solve p.1.1 p.1.2.1 p.1.2.2 p.2)
    (encPair (encPair eV (encPair eL eL)) eL) eL := by
  unfold packRound; fun_prop

theorem fSol_poly : ComputableInPolyTime (fun p : (Mat × List ℕ × List ℕ) × ℕ × ℕ => fSol solve p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
    (encPair (encPair eV (encPair eL eL)) (encPair encUnary encUnary)) eL := hsolve.comp fMat_poly

@[fun_prop] theorem fSol' {α : Type} {enc : α ↪ List Bool} {V : α → Mat} {l b : α → List ℕ} {q a : α → ℕ}
    (hV : ComputableInPolyTime V enc eV) (hl : ComputableInPolyTime l enc eL) (hb : ComputableInPolyTime b enc eL)
    (hq : ComputableInPolyTime q enc encUnary) (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun x => fSol solve (V x) (l x) (b x) (q x) (a x)) enc eL :=
  (fSol_poly solve hsolve).comp (g := fun x => ((V x, l x, b x), q x, a x)) ((hV.prod (hl.prod hb)).prod (hq.prod ha))

theorem fScore_poly : ComputableInPolyTime (fun p : (Mat × List ℕ × List ℕ) × ℕ × ℕ => fScore solve p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
    (encPair (encPair eV (encPair eL eL)) (encPair encUnary encUnary)) Encoding.encRat := by
  unfold fScore; fun_prop

@[fun_prop] theorem keyF' {α : Type} {enc : α ↪ List Bool} {V : α → Mat} {l b : α → List ℕ} {p : α → ℕ × ℕ}
    (hV : ComputableInPolyTime V enc eV) (hl : ComputableInPolyTime l enc eL) (hb : ComputableInPolyTime b enc eL)
    (hp : ComputableInPolyTime p enc (encPair encUnary encUnary)) :
    ComputableInPolyTime (fun x => keyF solve (V x) (l x) (b x) (p x)) enc (encPair Encoding.encRat encUnary) := by
  have h := (fScore_poly solve hsolve).comp (g := fun x => ((V x, l x, b x), (p x).1, (p x).2))
    ((hV.prod (hl.prod hb)).prod ((ComputableInPolyTime.fst' hp).prod (ComputableInPolyTime.snd' hp)))
  unfold keyF; fun_prop

theorem best_poly : ComputableInPolyTime (fun p : Mat × List ℕ × List ℕ => best solve p.1 p.2.1 p.2.2)
    (encPair eV (encPair eL eL)) (encPair encUnary encUnary) := by
  unfold best; fun_prop

@[fun_prop] theorem best' {α : Type} {enc : α ↪ List Bool} {V : α → Mat} {l b : α → List ℕ}
    (hV : ComputableInPolyTime V enc eV) (hl : ComputableInPolyTime l enc eL) (hb : ComputableInPolyTime b enc eL) :
    ComputableInPolyTime (fun x => best solve (V x) (l x) (b x)) enc (encPair encUnary encUnary) :=
  (best_poly solve hsolve).comp (g := fun x => (V x, l x, b x)) (hV.prod (hl.prod hb))

theorem a7Step_poly : ComputableInPolyTime (fun p : (Mat × List ℕ) × List ℕ => a7Step solve p.1.1 p.1.2 p.2)
    (encPair (encPair eV eL) eL) eL := by
  unfold a7Step; fun_prop

end solver

end MixedEFM.PolyAlg


-- ===== PolyIter =====

open Turing.MultiTapeTM

namespace MixedEFM.PolyAlg

theorem len_encList_ge {α : Type} (enc : α ↪ List Bool) (l : List α) : l.length ≤ (encList enc l).length := by
  induction l with
  | nil => simp
  | cons a t ih => rw [encList_cons]; simp only [List.length_append, length_frame, List.length_cons]; omega

theorem len_eL (l : List ℕ) (B : ℕ) (h : ∀ x ∈ l, x ≤ B) : (eL l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [eL, encList_cons, List.length_append, length_frame, encUnary_apply, List.length_replicate,
      List.length_cons] at ih ⊢
    have ha := h a List.mem_cons_self
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    nlinarith

theorem mI_le (V : Mat) : mI V ≤ (eV V).length := by
  cases V with
  | nil => simp [mI]
  | cons r t =>
    simp only [mI, List.headD_cons, eV, encList_cons, List.length_append, length_frame]
    have := len_encList_ge Encoding.encRat r
    omega

theorem nA_le (V : Mat) : nA V ≤ (eV V).length := len_encList_ge _ V

/-- the size invariant of every loop state -/
def Small (V : Mat) (l : List ℕ) : Prop := l.length ≤ mI V ∧ ∀ x ∈ l, x ≤ mI V + nA V + 1

theorem small_size (V : Mat) (l : List ℕ) (h : Small V l) :
    (eL l).length ≤ 7 * ((eV V).length + 1) ^ 2 := by
  have h1 := len_eL l _ h.2
  have hm := mI_le V; have hn := nA_le V
  have h2 : l.length * (2 * (mI V + nA V + 1) + 1) ≤ (eV V).length * (2 * ((eV V).length + (eV V).length + 1) + 1) :=
    Nat.mul_le_mul (h.1.trans hm) (by omega)
  nlinarith

theorem iterS {π : Type} {encP : π ↪ List Bool} {par : Mat → π} {count : Mat → ℕ} {init : Mat → List ℕ}
    {step : π → List ℕ → List ℕ}
    (hpar : ComputableInPolyTime par eV encP) (hcount : ComputableInPolyTime count eV encUnary)
    (hinit : ComputableInPolyTime init eV eL)
    (hstep : ComputableInPolyTime (fun p : π × List ℕ => step p.1 p.2) (encPair encP eL) eL)
    (h0 : ∀ V, Small V (init V)) (hs : ∀ V l, Small V l → Small V (step (par V) l)) :
    ComputableInPolyTime (fun V => (step (par V))^[count V] (init V)) eV eL := by
  have := ComputableTidilyInPolyTime.iterateWith_spec hpar.tidy hcount.tidy hinit.tidy hstep.tidy
    (fun V _ l => Small V l) (fun V => h0 V) (fun V _ l _ hl => hs V l hl)
    (size := fun V => 7 * ((eV V).length + 1) ^ 2) (PolyBounded.of_forall_le 7 2 (fun _ => le_rfl))
    (fun V _ l _ hl => small_size V l hl)
  exact this.1.computableInPolyTime

theorem small_map (V : Mat) (f : ℕ → ℕ) (h : ∀ g, g < mI V → f g ≤ mI V + nA V + 1) :
    Small V ((List.range (mI V)).map f) := by
  refine ⟨by simp, fun x hx => ?_⟩
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
  exact h g (List.mem_range.mp hg)

theorem lg_le_small (V : Mat) (l : List ℕ) (h : Small V l) (g : ℕ) : lg l g ≤ mI V + nA V + 1 := by
  unfold lg
  rw [List.getD_eq_getElem?_getD]
  cases e : l[g]? with
  | none => simp
  | some x => simpa using h.2 x (List.mem_of_getElem? e)

theorem headD_le (l : List ℕ) (d B : ℕ) (hd : d ≤ B) (h : ∀ x ∈ l, x ≤ B) : l.headD d ≤ B := by
  cases l with
  | nil => simpa
  | cons a t => exact h a List.mem_cons_self

theorem labs_le (V : Mat) : ∀ x ∈ labs V, x ≤ mI V := by
  intro x hx; simp only [labs, List.mem_map, List.mem_range] at hx; omega

theorem nnL_le (V : Mat) (lab : List ℕ) (i : ℕ) : ∀ x ∈ nnL V lab i, x ≤ mI V :=
  fun x hx => labs_le V x (List.mem_filter.mp hx).1

theorem zsL_len_le (V : Mat) (lab : List ℕ) : (zsL V lab).length ≤ mI V := by
  unfold zsL; exact (List.length_filter_le _ _).trans (by simp)

/-! ### Phase 1 loops -/

theorem lab0_small (V : Mat) : Small V (lab0 V) := small_map V _ fun g hg => by split <;> omega

theorem mergeStep_small (V : Mat) (l : List ℕ) (h : Small V l) : Small V (mergeStep V l) := by
  unfold mergeStep
  simp only
  split
  · exact h
  · set c := ((List.range (nA V)).map (nnL V l)).filter (fun l => decide (2 ≤ l.length))
    have hc : ∀ L ∈ c, ∀ x ∈ L, x ≤ mI V := by
      intro L hL x hx
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hL).1
      exact nnL_le V l i x hx
    have hnew : ((c.headD []).getD 0 0) ≤ mI V := by
      rw [List.getD_eq_getElem?_getD]
      cases e : (c.headD [])[0]? with
      | none => simp
      | some x =>
        simp only [Option.getD_some]
        have hx := List.mem_of_getElem? e
        cases hcl : c with
        | nil => rw [hcl] at hx; simp at hx
        | cons L t => rw [hcl] at hx; exact hc L (by rw [hcl]; simp) x hx
    refine ⟨by simp [relabel, h.1], fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    split
    · omega
    · exact h.2 y hy

theorem absStep_small (V : Mat) (l : List ℕ) (h : Small V l) : Small V (absStep V l) := by
  unfold absStep
  simp only
  split
  · exact h
  · have hb : ((absPairs V l).headD (0, 0)).2 ≤ mI V := by
      cases e : absPairs V l with
      | nil => simp
      | cons p t =>
        have hp : p ∈ absPairs V l := by rw [e]; simp
        simp only [List.headD_cons]
        simp only [absPairs, List.mem_flatMap] at hp
        obtain ⟨c, -, hc⟩ := hp
        split at hc
        · simp only [List.mem_flatMap, List.mem_map, List.mem_filter] at hc
          obtain ⟨i, -, b, ⟨hb, -⟩, rfl⟩ := hc
          exact nnL_le V l i b hb
        · simp at hc
    unfold setAt
    exact small_map V _ fun g _ => by split <;> [omega; exact lg_le_small V l h g]

theorem lab2_poly : ComputableInPolyTime lab2 eV eL := by
  have := iterS (par := fun V => V) (count := mI) (init := lab0) (step := mergeStep)
    (by fun_prop) mI_poly lab0_poly mergeStep_poly lab0_small mergeStep_small
  exact this

theorem lab2_small (V : Mat) : Small V (lab2 V) := by
  unfold lab2
  generalize mI V = k
  induction k with
  | zero => exact lab0_small V
  | succ k ih => rw [Function.iterate_succ_apply']; exact mergeStep_small V _ ih

theorem lab3_poly : ComputableInPolyTime lab3 eV eL := by
  have := iterS (par := fun V => V) (count := mI) (init := lab2) (step := absStep)
    (by fun_prop) mI_poly lab2_poly absStep_poly lab2_small absStep_small
  exact this

theorem lab3_small (V : Mat) : Small V (lab3 V) := by
  unfold lab3
  generalize mI V = k
  induction k with
  | zero => exact lab2_small V
  | succ k ih => rw [Function.iterate_succ_apply']; exact absStep_small V _ ih

/-! ### local search loop -/

theorem fresh_le (V : Mat) (l : List ℕ) : fresh V l ≤ mI V :=
  headD_le _ _ _ (Nat.zero_le _) fun x hx => labs_le V x (List.mem_filter.mp hx).1

theorem lsStep_small (V : Mat) (l : List ℕ) (h : Small V l) : Small V (lsStep V l) := by
  have hf := fresh_le V l
  unfold lsStep
  split
  · split
    · exact h
    · unfold setAt; exact small_map V _ fun g _ => by split <;> [omega; exact lg_le_small V l h g]
  · unfold mergeAt; exact small_map V _ fun g _ => by split <;> [omega; exact lg_le_small V l h g]

theorem labF_poly : ComputableInPolyTime labF eV eL := by
  have := iterS (par := fun V => V) (count := fun V => (mI V + 1) * (mI V + 1)) (init := lab3) (step := lsStep)
    (by fun_prop) (by fun_prop) lab3_poly lsStep_poly lab3_small lsStep_small
  exact this

theorem labF_small (V : Mat) : Small V (labF V) := by
  unfold labF
  generalize (mI V + 1) * (mI V + 1) = k
  induction k with
  | zero => exact lab3_small V
  | succ k ih => rw [Function.iterate_succ_apply']; exact lsStep_small V _ ih

@[fun_prop] theorem labF' {α : Type} {enc : α ↪ List Bool} {V : α → Mat} (hV : ComputableInPolyTime V enc eV) :
    ComputableInPolyTime (fun x => labF (V x)) enc eL := labF_poly.comp hV

@[fun_prop] theorem lab3' {α : Type} {enc : α ↪ List Bool} {V : α → Mat} (hV : ComputableInPolyTime V enc eV) :
    ComputableInPolyTime (fun x => lab3 (V x)) enc eL := lab3_poly.comp hV

theorem asg0_small (V : Mat) : Small V (asg0 V) := small_map V _ fun _ _ => by omega

theorem asg0_poly : ComputableInPolyTime asg0 eV eL := by unfold asg0; fun_prop

@[fun_prop] theorem asg0' {α : Type} {enc : α ↪ List Bool} {V : α → Mat} (hV : ComputableInPolyTime V enc eV) :
    ComputableInPolyTime (fun x => asg0 (V x)) enc eL := asg0_poly.comp hV

/-! ### solver loops -/

theorem rowPick_le (V : Mat) (R sol : List ℕ) (g : ℕ) : rowPick V R sol g ≤ nA V := by
  unfold rowPick
  split
  · apply headD_le _ _ _ (Nat.zero_le _)
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at ht
    omega
  · apply headD_le _ _ _ (Nat.zero_le _)
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    simp only [List.mem_filter, List.mem_range] at ht
    omega

theorem pickA_le (sol rb : List ℕ) (n b : ℕ) : pickA sol rb n b ≤ n := by
  unfold pickA
  apply headD_le _ _ _ (Nat.zero_le _)
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  simp only [List.mem_filter, List.mem_range] at ht
  omega

theorem best_le (solve : Solver) (V : Mat) (lab asg : List ℕ) : (best solve V lab asg).1 + 1 ≤ mI V + 1 := by
  have hz := zsL_len_le V lab
  unfold best
  cases e : (prs V lab).filter (fun p => (prs V lab).all
      (fun p' => lexLe (keyF solve V lab asg p') (keyF solve V lab asg p))) with
  | nil =>
    simp
  | cons p t =>
    have hp : p ∈ prs V lab := (List.mem_filter.mp (by rw [e]; exact List.mem_cons_self)).1
    simp only [prs, List.mem_flatMap, List.mem_map, List.mem_range] at hp
    obtain ⟨q, hq, a, -, rfl⟩ := hp
    simp only [List.headD_cons]; omega

def rowsIt (solve : Solver) (V : Mat) : List ℕ := (rowsRound solve V (lab3 V))^[mI V + 1] (asg0 V)
def packIt1 (solve : Solver) (V : Mat) : List ℕ := packOwn solve V (labF V) (resid V (labF V) (asg0 V))
def packIt2 (solve : Solver) (V : Mat) : List ℕ := packOwn solve V (labF V) (resid V (labF V) (a7Loop solve V (labF V)))

section solver
variable (solve : List (List (Option ℚ × ℕ)) → List ℕ) (hsolve : ComputableInPolyTime solve eM eL)
include hsolve

theorem rowsIter_poly : ComputableInPolyTime
    (fun V => (rowsRound solve V (lab3 V))^[mI V + 1] (asg0 V)) eV eL := by
  have := iterS (par := fun V => (V, lab3 V)) (count := fun V => mI V + 1) (init := asg0)
    (step := fun q own => rowsRound solve q.1 q.2 own)
    (by fun_prop) (by fun_prop) asg0_poly (rowsRound_poly solve hsolve) asg0_small
    (fun V l h => small_map V _ fun g _ => by
      dsimp only
      split
      · have := rowPick_le V (labR V (lab3 V) l) (rowSol solve V (labR V (lab3 V) l)) g; omega
      · exact lg_le_small V l h g)
  exact this

theorem a7Iter_poly : ComputableInPolyTime (fun V => a7Loop solve V (labF V)) eV eL := by
  have := iterS (par := fun V => (V, labF V)) (count := mI) (init := asg0)
    (step := fun q own => a7Step solve q.1 q.2 own)
    (by fun_prop) mI_poly asg0_poly (a7Step_poly solve hsolve) asg0_small
    (fun V l h => small_map V _ fun g _ => by
      dsimp only
      split
      · have := best_le solve V (labF V) l; omega
      · exact lg_le_small V l h g)
  exact this

@[fun_prop] theorem a7Iter' {α : Type} {enc : α ↪ List Bool} {V : α → Mat} (hV : ComputableInPolyTime V enc eV) :
    ComputableInPolyTime (fun x => a7Loop solve (V x) (labF (V x))) enc eL := (a7Iter_poly solve hsolve).comp hV

theorem packIter_poly {bl : Mat → List ℕ} (hbl : ComputableInPolyTime bl eV eL) :
    ComputableInPolyTime (fun V => packOwn solve V (labF V) (bl V)) eV eL := by
  have := iterS (par := fun V => (V, labF V, bl V)) (count := mI) (init := asg0)
    (step := fun q own => packRound solve q.1 q.2.1 q.2.2 own)
    (by fun_prop) mI_poly asg0_poly (packRound_poly solve hsolve) asg0_small
    (fun V l h => small_map V _ fun g _ => by
      dsimp only
      split
      · have := pickA_le (packSol solve V (labF V) (remB V (labF V) (bl V) l)) (remB V (labF V) (bl V) l) (nA V)
          (lg (labF V) g); omega
      · exact lg_le_small V l h g)
  exact this

@[fun_prop] theorem rowsIt' {α : Type} {enc : α ↪ List Bool} {V : α → Mat} (hV : ComputableInPolyTime V enc eV) :
    ComputableInPolyTime (fun x => rowsIt solve (V x)) enc eL := (rowsIter_poly solve hsolve).comp hV

@[fun_prop] theorem packIt1' {α : Type} {enc : α ↪ List Bool} {V : α → Mat} (hV : ComputableInPolyTime V enc eV) :
    ComputableInPolyTime (fun x => packIt1 solve (V x)) enc eL :=
  (packIter_poly solve hsolve (bl := fun V => resid V (labF V) (asg0 V)) (by fun_prop)).comp hV

@[fun_prop] theorem packIt2' {α : Type} {enc : α ↪ List Bool} {V : α → Mat} (hV : ComputableInPolyTime V enc eV) :
    ComputableInPolyTime (fun x => packIt2 solve (V x)) enc eL :=
  (packIter_poly solve hsolve (bl := fun V => resid V (labF V) (a7Loop solve V (labF V))) (by fun_prop)).comp hV

theorem outI_poly : ComputableInPolyTime (outI solve) eV eL := by
  have e : outI solve = fun V => (List.range (mI V)).map (fun g => lg (rowsIt solve V) g - 1) := rfl
  rw [e]; fun_prop

theorem outII1_poly : ComputableInPolyTime (outII1 solve) eV eL := by
  have e : outII1 solve = fun V => (List.range (mI V)).map (fun g => lg (packIt1 solve V) g - 1) := rfl
  rw [e]; fun_prop

theorem outII2_poly : ComputableInPolyTime (outII2 solve) eV eL := by
  have e : outII2 solve = fun V => (List.range (mI V)).map (fun g =>
    if lg (labF V) g = 0 then
      (fSol solve V (labF V) (a7Loop solve V (labF V)) (best solve V (labF V) (a7Loop solve V (labF V))).1
        (best solve V (labF V) (a7Loop solve V (labF V))).2).getD ((zsL V (labF V)).idxOf g) 0
    else if 0 < lg (a7Loop solve V (labF V)) g then
      (fSol solve V (labF V) (a7Loop solve V (labF V)) (best solve V (labF V) (a7Loop solve V (labF V))).1
        (best solve V (labF V) (a7Loop solve V (labF V))).2).getD (lg (a7Loop solve V (labF V)) g - 1) 0
    else lg (packIt2 solve V) g - 1) := rfl
  rw [e]; fun_prop

theorem algV_poly : ComputableInPolyTime (algV solve) eV eL := by
  have h1 := outI_poly solve hsolve
  have h2 := outII1_poly solve hsolve
  have h3 := outII2_poly solve hsolve
  unfold algV isCaseI
  fun_prop

end solver

end MixedEFM.PolyAlg


-- ===== Core =====

open Turing.MultiTapeTM

namespace MixedEFM.PolyAlg

theorem core_alg_aux :
    ∃ alg : List (List ℚ) → List ℕ,
      ComputableInPolyTime alg (encList (encList Encoding.encRat)) (encList encUnary) ∧
      ∀ I : RatInstance, 0 < I.n → 0 < I.m → ∃ A : Allocation (Fin I.n) (Fin I.m),
        alg (List.ofFn fun i => List.ofFn (I.value i)) =
            List.ofFn (fun g => ((A.owner g : Fin I.n) : ℕ)) ∧
          Fairness.EF1 I.toModel A ∧ Fairness.EnvyFreeable I.toModel A := by
  obtain ⟨solve, hpoly, hspec⟩ := LexAssign.lex_assignment_polytime
  refine ⟨algV solve, algV_poly solve hpoly, fun I hn _ => ?_⟩
  exact algV_correct I.value hn hspec

end MixedEFM.PolyAlg


open Turing.MultiTapeTM in
theorem solution :
    ∃ alg : List (List ℚ) → List ℕ,
      ComputableInPolyTime alg (encList (encList Encoding.encRat)) (encList encUnary) ∧
      ∀ I : MixedEFM.RatInstance, 0 < I.n → 0 < I.m → ∃ A : MixedEFM.Allocation (Fin I.n) (Fin I.m),
        alg (List.ofFn fun i => List.ofFn (I.value i)) =
            List.ofFn (fun g => ((A.owner g : Fin I.n) : ℕ)) ∧
          MixedEFM.Fairness.EF1 I.toModel A ∧ MixedEFM.Fairness.EnvyFreeable I.toModel A :=
  MixedEFM.PolyAlg.core_alg_aux

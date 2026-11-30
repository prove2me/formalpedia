-- Prove2me | solution 1 for BipartiteVRM.Competitive.Proof.stable_facts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:07:25.316137+00:00
-- url     : https://prove2.me/submissions/894b6626-a289-48d0-94c5-b08dbcf8dffd

import Theorems.hex_af.hex_8e.Thm_BipartiteVRM_Competitive_Proof_engine_inv
import Theorems.hex_a9.hex_85.Thm_BipartiteVRM_Competitive_Proof_step_cases
import Theorems.hex_b7.hex_31.Thm_BipartiteVRM_Competitive_Proof_exec_correct

set_option autoImplicit false

open Classical BipartiteVRM.Competitive

namespace STAB

theorem filter_last (f : ℕ → View) (t : ℝ) (p : View → Bool)
    (hp : ∀ b, p b = true ↔ b.clock ≤ t) (h0 : (f 0).clock ≤ t) (d : View) :
    ∀ N : ℕ, ∃ k ≤ N, (((List.range (N + 1)).map f).filter p).getLastD d = f k ∧
      (f k).clock ≤ t ∧ (k = N ∨ t < (f (k + 1)).clock) := by
  intro N
  induction N with
  | zero =>
    refine ⟨0, le_rfl, ?_, h0, Or.inl rfl⟩
    have : p (f 0) = true := (hp _).2 h0
    simp [this]
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.filter_append]
    by_cases hc : (f (N + 1)).clock ≤ t
    · have : p (f (N + 1)) = true := (hp _).2 hc
      refine ⟨N + 1, le_rfl, ?_, hc, Or.inl rfl⟩
      simp [this]
    · have : p (f (N + 1)) = false := by
        cases h : p (f (N + 1)) with
        | false => rfl
        | true => exact absurd ((hp _).1 h) hc
      obtain ⟨k, hk, h1, h2, h3⟩ := ih
      refine ⟨k, hk.trans (Nat.le_succ N), ?_, h2, ?_⟩
      · have e : List.filter p (List.map f [N + 1]) = [] := by simp [this]
        rw [e, List.append_nil]; exact h1
      · right
        rcases h3 with h3 | h3
        · subst h3; exact lt_of_not_ge hc
        · exact h3

theorem mem_listsUpTo (A : Finset Vertex) : ∀ (n : ℕ) (l : List Vertex),
    (∀ x ∈ l, x ∈ A) → l.length ≤ n → l ∈ listsUpTo A n := by
  intro n
  induction n with
  | zero => intro l _ hl; simp at hl; subst hl; simp [listsUpTo]
  | succ n ih =>
    intro l hA hl
    cases l with
    | nil => simp [listsUpTo]
    | cons x l =>
      simp only [listsUpTo, Finset.mem_union, Finset.mem_image, Finset.mem_product]
      right
      refine ⟨(x, l), ⟨hA x (by simp), ih l (fun y hy => hA y (by simp [hy])) ?_⟩, rfl⟩
      simpa using hl

theorem chain_mem {A : Finset Vertex} {M : Matching} : ∀ (l : List Vertex),
    l.IsChain (residualArc A M) → 2 ≤ l.length → ∀ x ∈ l, x ∈ A := by
  intro l
  induction l with
  | nil => intro _ h; simp at h
  | cons x l ih =>
    intro hc hl y hy
    cases l with
    | nil => simp at hl
    | cons z l =>
      rw [List.isChain_cons] at hc
      have hxz : residualArc A M x z := hc.1 z (by simp)
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hxz.1
      · cases l with
        | nil =>
          simp at hy; subst hy; exact hxz.2.1
        | cons w l => exact ih hc.2 (by simp) y hy

theorem aug_vertices {A : Finset Vertex} {M : Matching} {r : ℕ} {P : List Vertex}
    (h : Augmenting A M r P) : ∀ x ∈ P, x ∈ A :=
  chain_mem P h.2.2.2.2.1 h.2.2.2.2.2

theorem mem_augmentingPaths {A : Finset Vertex} {M : Matching} {r : ℕ} {P : List Vertex}
    (h : Augmenting A M r P) : P ∈ augmentingPaths A M r := by
  unfold augmentingPaths
  rw [Finset.mem_filter]
  refine ⟨mem_listsUpTo A _ P (aug_vertices h) ?_, h⟩
  have hsub : P.toFinset ⊆ A := fun x hx => aug_vertices h x (List.mem_toFinset.1 hx)
  have := Finset.card_le_card hsub
  rwa [List.toFinset_card_of_nodup h.1] at this

theorem mem_pathEdges {P : List Vertex} {e : Edge} (he : e ∈ pathEdges P) :
    (Sum.inl e.1 : Vertex) ∈ P ∧ (Sum.inr e.2 : Vertex) ∈ P := by
  unfold pathEdges at he
  rw [List.mem_toFinset, List.mem_filterMap] at he
  obtain ⟨⟨u, v⟩, huv, hpe⟩ := he
  have hu : u ∈ P := (List.of_mem_zip huv).1
  have hv : v ∈ P := List.mem_of_mem_tail (List.of_mem_zip huv).2
  cases u with
  | inl r =>
    cases v with
    | inl _ => simp [pairEdge] at hpe
    | inr s => simp [pairEdge] at hpe; subst hpe; exact ⟨hu, hv⟩
  | inr s =>
    cases v with
    | inl r => simp [pairEdge] at hpe; subst hpe; exact ⟨hv, hu⟩
    | inr _ => simp [pairEdge] at hpe

theorem netCost_congr {D D' : Edge → ℝ} {γ : ℝ} {M : Matching} {P : List Vertex}
    (h : ∀ e ∈ pathEdges P, D e = D' e) : netCost D γ M P = netCost D' γ M P := by
  unfold netCost
  rw [Finset.sum_congr rfl (fun e he => h e (Finset.mem_sdiff.1 he).1),
    Finset.sum_congr rfl (fun e he => h e (Finset.mem_inter.1 he).1)]


theorem applyEvent_clock (γ : ℝ) (tie : TieRule) (h : List View) (p : View) (e : EventChoice) :
    (applyEvent γ tie h p e).clock = p.clock := by
  cases e with
  | arrival v =>
    cases v with
    | inl r => simp [applyEvent]
    | inr s => simp [applyEvent, recache]
  | augmentation r =>
    simp only [applyEvent]
    split
    · rfl
    · split
      · rfl
      · simp [recache]

theorem step_clock {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (tie : TieRule)
    (h : List View) (b : View) : (step I γ tie h b).clock = (prepared I γ b).clock := by
  unfold step
  simp only []
  split
  · exact applyEvent_clock _ _ _ _ _
  · rfl

theorem state_succ {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (tie : TieRule) (n : ℕ)
    (hn : ¬ halted I γ (state I γ tie n)) :
    history I γ tie (n + 1) = history I γ tie n ++ [state I γ tie (n + 1)] ∧
    state I γ tie (n + 1) = step I γ tie (history I γ tie n) (state I γ tie n) := by
  have hh : history I γ tie (n + 1) =
      history I γ tie n ++ [step I γ tie (history I γ tie n) (state I γ tie n)] := by
    show (if halted I γ ((history I γ tie n).getLastD initialView) then _ else _) = _
    exact if_neg hn
  have hs : state I γ tie (n + 1) = step I γ tie (history I γ tie n) (state I γ tie n) := by
    unfold state; rw [hh, List.getLastD_concat]; rfl
  exact ⟨by rw [hh, hs], hs⟩

theorem stop_spec {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (tie : TieRule)
    (hex : ∃ n, halted I γ (state I γ tie n)) :
    halted I γ (state I γ tie (stopIndex I γ tie)) ∧
      ∀ n < stopIndex I γ tie, ¬ halted I γ (state I γ tie n) := by
  have hs : stopIndex I γ tie = Nat.find hex := by unfold stopIndex; rw [dif_pos hex]
  rw [hs]
  exact ⟨Nat.find_spec hex, fun n hn => Nat.find_min hex hn⟩

theorem history_eq {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (tie : TieRule)
    (hex : ∃ n, halted I γ (state I γ tie n)) :
    ∀ n ≤ stopIndex I γ tie, history I γ tie n = (List.range (n + 1)).map (state I γ tie) := by
  intro n
  induction n with
  | zero => intro _; simp [state, history]
  | succ n ih =>
    intro hn
    have hnh := (stop_spec I γ tie hex).2 n (by omega)
    rw [(state_succ I γ tie n hnh).1, ih (by omega), List.range_succ (n := n + 1), List.map_append]
    rfl

theorem time_le_clock {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (hγ : 1 < γ)
    (tie : TieRule) : ∀ n, ∀ ev ∈ (state I γ tie n).output, ev.time ≤ (state I γ tie n).clock := by
  intro n
  induction n with
  | zero => simp [state, history, initialView]
  | succ n ih =>
    have hmono := (Proof.engine_inv I γ hγ tie n).2.2.2.2.1
    rcases Proof.step_cases I γ hγ tie n with ⟨_, ho⟩ | ⟨r, s, P, _, _, _, ho, _⟩
    · intro ev hev; rw [ho] at hev; exact (ih ev hev).trans hmono
    · intro ev hev
      rw [ho, List.mem_append] at hev
      rcases hev with hev | hev
      · exact (ih ev hev).trans hmono
      · simp at hev; subst hev; exact le_rfl

theorem output_prefix {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (hγ : 1 < γ)
    (tie : TieRule) (k : ℕ) : ∀ N, k ≤ N → (state I γ tie k).output <+: (state I γ tie N).output := by
  intro N hN
  induction N with
  | zero => have : k = 0 := by omega
            subst this; exact List.prefix_refl _
  | succ N ih =>
    rcases Nat.lt_or_ge k (N + 1) with h | h
    · exact (ih (by omega)).trans (Proof.engine_inv I γ hγ tie N).2.2.2.2.2
    · have : k = N + 1 := by omega
      subst this; exact List.prefix_refl _


theorem stateAt_eq {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (tie : TieRule)
    (hex : ∃ n, halted I γ (state I γ tie n)) (t : ℝ) (ht : 0 ≤ t) :
    ∃ k ≤ stopIndex I γ tie, stateAt I γ tie t = state I γ tie k ∧
      (state I γ tie k).clock ≤ t ∧
      (k = stopIndex I γ tie ∨ t < (state I γ tie (k + 1)).clock) := by
  have h0 : (state I γ tie 0).clock ≤ t := by simpa [state, history, initialView] using ht
  obtain ⟨k, hk, h1, h2, h3⟩ := filter_last (state I γ tie) t (fun b => decide (b.clock ≤ t))
    (fun b => by simp) h0 initialView (stopIndex I γ tie)
  refine ⟨k, hk, ?_, h2, h3⟩
  unfold stateAt finalHistory
  rw [history_eq I γ tie hex _ le_rfl]
  convert h1

theorem reveal_inserted {X : Type*} [MetricSpace X] (I : Input X) (b : View) :
    (reveal I b).inserted = b.inserted := rfl
theorem reveal_off {X : Type*} [MetricSpace X] (I : Input X) (b : View) :
    (reveal I b).off = b.off := rfl
theorem reveal_cache {X : Type*} [MetricSpace X] (I : Input X) (b : View) :
    (reveal I b).cache = b.cache := rfl
theorem reveal_clock {X : Type*} [MetricSpace X] (I : Input X) (b : View) :
    (reveal I b).clock = b.clock := rfl
theorem reveal_freeRequests {X : Type*} [MetricSpace X] (I : Input X) (b : View) :
    (reveal I b).freeRequests = b.freeRequests := rfl

theorem mem_arrived {X : Type*} (I : Input X) (c : ℝ) (v : Vertex) :
    v ∈ I.arrived c ↔ v ∈ I.items ∧ I.arrival v ≤ c := by
  unfold Input.arrived; simp

theorem reveal_visible {X : Type*} [MetricSpace X] (I : Input X) (b : View) :
    (reveal I b).visible = I.arrived b.clock := rfl

theorem reveal_arrival {X : Type*} [MetricSpace X] (I : Input X) (b : View) (v : Vertex)
    (hv : v ∈ I.items) (ha : I.arrival v ≤ b.clock) : (reveal I b).arrival v = I.arrival v := by
  show (if v ∈ I.arrived b.clock then I.arrival v else 0) = I.arrival v
  rw [if_pos ((mem_arrived I _ v).2 ⟨hv, ha⟩)]

theorem reveal_edgeTA {X : Type*} [MetricSpace X] (I : Input X) (b : View) (e : Edge)
    (h1 : (Sum.inl e.1 : Vertex) ∈ I.items ∧ I.arrival (Sum.inl e.1) ≤ b.clock)
    (h2 : (Sum.inr e.2 : Vertex) ∈ I.items ∧ I.arrival (Sum.inr e.2) ≤ b.clock) :
    (reveal I b).edgeTA e = edgeDistance I e := by
  have m1 := (mem_arrived I b.clock _).2 h1
  have m2 := (mem_arrived I b.clock _).2 h2
  show (if Sum.inl e.1 ∈ I.arrived b.clock ∧ Sum.inr e.2 ∈ I.arrived b.clock then
      dist (I.location (Sum.inl e.1)) (I.location (Sum.inr e.2)) else 0) +
    |(if Sum.inl e.1 ∈ I.arrived b.clock then I.arrival (Sum.inl e.1) else 0) -
      (if Sum.inr e.2 ∈ I.arrived b.clock then I.arrival (Sum.inr e.2) else 0)| = _
  rw [if_pos ⟨m1, m2⟩, if_pos m1, if_pos m2]
  rfl

theorem mem_freeRequests (b : View) (r : ℕ) :
    r ∈ b.freeRequests ↔ (Sum.inl r : Vertex) ∈ b.inserted ∧ ¬ saturated b.off (Sum.inl r) := by
  unfold View.freeRequests
  simp only [List.mem_toFinset, List.mem_filterMap, Finset.mem_toList]
  constructor
  · rintro ⟨v, hv, hr⟩
    cases v with
    | inl r' =>
      by_cases hs : saturated b.off (Sum.inl r')
      · simp [hs] at hr
      · simp [hs] at hr; subst hr; exact ⟨hv, hs⟩
    | inr _ => simp at hr
  · rintro ⟨hv, hs⟩
    exact ⟨Sum.inl r, hv, by simp [hs]⟩


theorem next_info {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (tie : TieRule) (k : ℕ) (t : ℝ)
    (hk : ¬ halted I γ (state I γ tie k)) (hle : (state I γ tie k).clock ≤ t)
    (hlt : t < (state I γ tie (k + 1)).clock) :
    choices γ (reveal I (state I γ tie k)) = ∅ ∧
      ∃ T : ℝ, nextTime I γ (reveal I (state I γ tie k)) = (T : WithTop ℝ) ∧ t < T := by
  set b := state I γ tie k with hb
  have hc : (state I γ tie (k + 1)).clock = (prepared I γ b).clock := by
    rw [(state_succ I γ tie k hk).2, step_clock]
  have hch : choices γ (reveal I b) = ∅ := by
    by_contra hne
    have hne' : (choices γ (reveal I b)).Nonempty := Finset.nonempty_iff_ne_empty.2 hne
    have : prepared I γ b = reveal I b := by
      unfold prepared; simp only []; exact if_pos hne'
    rw [hc, this, reveal_clock] at hlt
    linarith
  refine ⟨hch, ?_⟩
  have hne : ¬ (choices γ (reveal I b)).Nonempty := by rw [hch]; simp
  rcases hT : nextTime I γ (reveal I b) with _ | T
  · exact absurd ⟨hch, hT⟩ hk
  · refine ⟨T, rfl, ?_⟩
    have : prepared I γ b = reveal I { reveal I b with clock := max (reveal I b).clock T } := by
      unfold prepared; simp only []; rw [if_neg hne, hT]
    rw [hc, this, reveal_clock, reveal_clock] at hlt
    simp only [] at hlt
    rcases le_total b.clock T with h | h
    · rw [max_eq_right h] at hlt; exact hlt
    · rw [max_eq_left h] at hlt; linarith


theorem mem_minimumPaths {A : Finset Vertex} {D : Edge → ℝ} {γ : ℝ} {M : Matching} {r : ℕ}
    {P : List Vertex} (h : P ∈ minimumPaths A D γ M r) :
    P ∈ augmentingPaths A M r ∧ ∀ Q ∈ augmentingPaths A M r, netCost D γ M P ≤ netCost D γ M Q := by
  unfold minimumPaths at h
  simp only [] at h
  exact Finset.mem_filter.1 h

theorem aug_of_mem {A : Finset Vertex} {M : Matching} {r : ℕ} {P : List Vertex}
    (h : P ∈ augmentingPaths A M r) : Augmenting A M r P := by
  unfold augmentingPaths at h
  exact (Finset.mem_filter.1 h).2

end STAB

theorem solution {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (hγ : 1 < γ)
    (tie : TieRule) (t : ℝ) (ht : 0 ≤ t) :
    (∀ v ∈ I.items, I.arrival v ≤ t → v ∈ (stateAt I γ tie t).inserted) ∧
    (∀ v ∈ (stateAt I γ tie t).inserted, v ∈ I.items ∧ I.arrival v ≤ t) ∧
    IsMatching I.requests I.servers (stateAt I γ tie t).off ∧
    (∀ e ∈ (stateAt I γ tie t).off, Sum.inl e.1 ∈ (stateAt I γ tie t).inserted ∧
        Sum.inr e.2 ∈ (stateAt I γ tie t).inserted) ∧
    (∀ r ∈ freeAt I γ tie t, ∀ P : List Vertex,
        Augmenting (stateAt I γ tie t).inserted (stateAt I γ tie t).off r P →
        γ * (t - I.arrival (.inl r)) <
          netCost (edgeDistance I) γ (stateAt I γ tie t).off P) ∧
    (∀ ev ∈ output I γ tie, I.arrival (.inl ev.request) ≤ t → t < ev.time →
        ev.request ∈ freeAt I γ tie t) := by
  have hex : ∃ n, halted I γ (state I γ tie n) := (Proof.exec_correct I γ hγ tie).1
  obtain ⟨hhaltN, -⟩ := STAB.stop_spec I γ tie hex
  obtain ⟨k, hkN, hk, hck, hnext⟩ := STAB.stateAt_eq I γ tie hex t ht
  have hfree : ∀ r, r ∈ freeAt I γ tie t ↔ r ∈ I.requests ∧ I.arrival (.inl r) ≤ t ∧
      ¬ saturated (state I γ tie k).off (.inl r) := by
    intro r; unfold freeAt; rw [hk]; simp
  rw [hk]
  set b := state I γ tie k with hb
  obtain ⟨hSV, hCV, hdata, hdist, -, -⟩ := Proof.engine_inv I γ hγ tie k
  have hγ0 : 0 < γ := by linarith
  -- information about the next event time
  have hinfo : (choices γ (reveal I b) = ∅ ∧ nextTime I γ (reveal I b) = ⊤) ∨
      (choices γ (reveal I b) = ∅ ∧
        ∃ T : ℝ, nextTime I γ (reveal I b) = (T : WithTop ℝ) ∧ t < T) := by
    rcases hnext with h | h
    · left; rw [hb, h]; exact hhaltN
    · right
      have hnh : ¬ halted I γ (state I γ tie k) := by
        intro hh
        have hs : state I γ tie (k + 1) = state I γ tie k := by
          have hh' : history I γ tie (k + 1) = history I γ tie k := by
            show (if halted I γ ((history I γ tie k).getLastD initialView) then _ else _) = _
            exact if_pos hh
          unfold state; rw [hh']
        rw [hs] at h; linarith
      exact STAB.next_info I γ tie k t hnh hck h
  have hchoices : choices γ (reveal I b) = ∅ := by rcases hinfo with h | h <;> exact h.1
  -- clause 1
  have c1 : ∀ v ∈ I.items, I.arrival v ≤ t → v ∈ b.inserted := by
    intro v hv hav
    have hvis : v ∈ (reveal I b).visible := by
      by_contra hnv
      have hle : nextArrival I (reveal I b) ≤ (I.arrival v : WithTop ℝ) :=
        Finset.inf_le (Finset.mem_sdiff.2 ⟨hv, hnv⟩)
      rcases hinfo with ⟨_, h⟩ | ⟨_, T, hT, hTt⟩
      · have : nextArrival I (reveal I b) = ⊤ := (min_eq_top.1 h).1
        rw [this] at hle; exact WithTop.coe_ne_top (le_top.antisymm hle)
      · have h1 : (T : WithTop ℝ) ≤ nextArrival I (reveal I b) := by
          rw [← hT]; exact min_le_left _ _
        have := WithTop.coe_le_coe.1 (h1.trans hle)
        linarith
    by_contra hni
    have hmem : EventChoice.arrival v ∈ choices γ (reveal I b) := by
      unfold choices
      simp only [Finset.mem_union, Finset.mem_image]
      left; exact ⟨v, Finset.mem_sdiff.2 ⟨hvis, by rwa [STAB.reveal_inserted]⟩, rfl⟩
    rw [hchoices] at hmem; simp at hmem
  have hins : ∀ v ∈ b.inserted, v ∈ I.items ∧ I.arrival v ≤ t := fun v hv =>
    ⟨hSV.2.1 (hSV.1 hv), (hdata v hv).1.trans hck⟩
  have hTA : ∀ e : Edge, (Sum.inl e.1 : Vertex) ∈ b.inserted → (Sum.inr e.2 : Vertex) ∈ b.inserted →
      b.edgeTA e = edgeDistance I e := by
    intro e h1 h2
    show b.distance (.inl e.1) (.inr e.2) + |b.arrival (.inl e.1) - b.arrival (.inr e.2)| = _
    rw [hdist _ h1 _ h2, (hdata _ h1).2, (hdata _ h2).2]; rfl
  have hTA' : ∀ e : Edge, (Sum.inl e.1 : Vertex) ∈ b.inserted → (Sum.inr e.2 : Vertex) ∈ b.inserted →
      (reveal I b).edgeTA e = edgeDistance I e := by
    intro e h1 h2
    exact STAB.reveal_edgeTA I b e ⟨hSV.2.1 (hSV.1 h1), (hdata _ h1).1⟩
      ⟨hSV.2.1 (hSV.1 h2), (hdata _ h2).1⟩
  have hcongr : ∀ (D : Edge → ℝ) (P : List Vertex), (∀ x ∈ P, x ∈ b.inserted) →
      (∀ e : Edge, (Sum.inl e.1 : Vertex) ∈ b.inserted → (Sum.inr e.2 : Vertex) ∈ b.inserted →
        D e = edgeDistance I e) →
      netCost D γ b.off P = netCost (edgeDistance I) γ b.off P := by
    intro D P hP hD
    apply STAB.netCost_congr
    intro e he
    have := STAB.mem_pathEdges he
    exact hD e (hP _ this.1) (hP _ this.2)
  refine ⟨c1, hins, hSV.2.2.1, hSV.2.2.2.1, ?_, ?_⟩
  · -- clause 5
    intro r hr P hP
    obtain ⟨hrR, hrt, hrs⟩ := (hfree r).1 hr
    have hrI : (Sum.inl r : Vertex) ∈ I.items := by
      unfold Input.items; simp [hrR]
    have hrfree : r ∈ b.freeRequests := (STAB.mem_freeRequests b r).2 ⟨c1 _ hrI hrt, hrs⟩
    have hPmem := STAB.mem_augmentingPaths hP
    have hcache : b.cache r ≠ none := by
      intro hn
      have := ((hCV r hrfree).1).1 hn
      rw [this] at hPmem; simp at hPmem
    obtain ⟨P0, hP0⟩ := Option.ne_none_iff_exists'.1 hcache
    obtain ⟨hP0aug, hP0min⟩ := STAB.mem_minimumPaths ((hCV r hrfree).2 P0 hP0)
    have hP0v := STAB.aug_vertices (STAB.aug_of_mem hP0aug)
    have hPv := STAB.aug_vertices hP
    have hmin : netCost (edgeDistance I) γ b.off P0 ≤ netCost (edgeDistance I) γ b.off P := by
      have := hP0min P hPmem
      rwa [hcongr _ P0 hP0v hTA, hcongr _ P hPv hTA] at this
    have hrdy : (reveal I b).readyTime γ r =
        ((I.arrival (.inl r) + netCost (edgeDistance I) γ b.off P0 / γ : ℝ) : WithTop ℝ) := by
      unfold View.readyTime
      rw [STAB.reveal_cache, hP0]
      simp only []
      rw [STAB.reveal_arrival I b _ hrI (hdata _ (c1 _ hrI hrt)).1, STAB.reveal_off,
        hcongr _ P0 hP0v hTA']
    have hle : nextAlarm γ (reveal I b) ≤ (reveal I b).readyTime γ r := by
      unfold nextAlarm
      exact Finset.inf_le (by rw [STAB.reveal_freeRequests]; exact hrfree)
    rcases hinfo with ⟨_, h⟩ | ⟨_, T, hT, hTt⟩
    · have : nextAlarm γ (reveal I b) = ⊤ := (min_eq_top.1 h).2
      rw [this, hrdy] at hle
      exact (WithTop.coe_ne_top (le_top.antisymm hle)).elim
    · have h1 : (T : WithTop ℝ) ≤ nextAlarm γ (reveal I b) := by
        rw [← hT]; exact min_le_right _ _
      have h2 := WithTop.coe_le_coe.1 ((h1.trans hle).trans_eq hrdy)
      have h3 : t - I.arrival (.inl r) < netCost (edgeDistance I) γ b.off P0 / γ := by linarith
      rw [lt_div_iff₀ hγ0] at h3
      linarith
  · -- clause 6
    intro ev hev hat hta
    have hfinal : output I γ tie = (state I γ tie (stopIndex I γ tie)).output := rfl
    have hSVN := (Proof.engine_inv I γ hγ tie (stopIndex I γ tie)).1
    rw [hfinal] at hev
    have hreq : ev.request ∈ I.requests := by
      have hmem : (ev.request, ev.server) ∈ eventEdges (state I γ tie (stopIndex I γ tie)).output := by
        unfold eventEdges; simp only [List.mem_toFinset, List.mem_map]; exact ⟨ev, hev, rfl⟩
      exact (hSVN.2.2.2.2.1.1 _ hmem).2.1
    refine (hfree _).2 ⟨hreq, hat, ?_⟩
    intro hsat
    rw [hSV.2.2.2.2.2.2.2.1] at hsat
    simp only [saturated, eventEdges, Finset.mem_image, List.mem_toFinset, List.mem_map] at hsat
    obtain ⟨_, ⟨ev', hev', rfl⟩, hreq'⟩ := hsat
    have hev'N : ev' ∈ (state I γ tie (stopIndex I γ tie)).output :=
      (STAB.output_prefix I γ hγ tie k _ hkN).subset hev'
    have htime := STAB.time_le_clock I γ hγ tie k ev' hev'
    have heq : ev' = ev := List.inj_on_of_nodup_map hSVN.2.2.2.2.2.1 hev'N hev hreq'
    subst heq
    linarith

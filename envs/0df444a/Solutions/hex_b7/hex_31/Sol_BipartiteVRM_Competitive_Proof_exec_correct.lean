-- Prove2me | solution 1 for BipartiteVRM.Competitive.Proof.exec_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:07:10.792866+00:00
-- url     : https://prove2.me/submissions/71ef6700-09a0-4df8-9bed-2e0fd18a6150

import Theorems.hex_af.hex_8e.Thm_BipartiteVRM_Competitive_Proof_engine_inv

set_option autoImplicit false

open Classical

namespace BipartiteVRM.Competitive.EXEC

open BipartiteVRM.Competitive

variable {X : Type*} [MetricSpace X]
set_option linter.unusedSectionVars false

theorem chain_zip {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α}, l.IsChain R → ∀ uv ∈ l.zip l.tail, R uv.1 uv.2
  | [], _, uv, h => by simp at h
  | [_], _, uv, h => by simp at h
  | a :: b :: l, hc, uv, h => by
    rw [List.isChain_cons_cons] at hc
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with h | h
    · subst h; exact hc.1
    · exact chain_zip hc.2 uv (by simpa using h)

theorem pathEdges_mem {A : Finset Vertex} {M : Matching} {P : List Vertex}
    (hc : P.IsChain (residualArc A M)) {e : Edge} (he : e ∈ pathEdges P) :
    Sum.inl e.1 ∈ A ∧ Sum.inr e.2 ∈ A := by
  unfold pathEdges at he
  rw [List.mem_toFinset, List.mem_filterMap] at he
  obtain ⟨uv, huv, hp⟩ := he
  have hR := chain_zip hc uv huv
  obtain ⟨u, v⟩ := uv
  rcases u with r | s <;> rcases v with r' | s' <;> simp [pairEdge] at hp
  · subst hp; exact ⟨hR.1, hR.2.1⟩
  · subst hp; exact ⟨hR.2.1, hR.1⟩

theorem netCost_congr {D D' : Edge → ℝ} {γ : ℝ} {M : Matching} {P : List Vertex}
    (h : ∀ e ∈ pathEdges P, D e = D' e) : netCost D γ M P = netCost D' γ M P := by
  unfold netCost
  rw [Finset.sum_congr rfl (fun e he => h e (Finset.mem_sdiff.mp he).1),
    Finset.sum_congr rfl (fun e he => h e (Finset.mem_inter.mp he).1)]

theorem mem_freeRequests (b : View) (r : ℕ) :
    r ∈ b.freeRequests ↔ Sum.inl r ∈ b.inserted ∧ ¬ saturated b.off (Sum.inl r) := by
  unfold View.freeRequests
  simp only [List.mem_toFinset, List.mem_filterMap, Finset.mem_toList]
  constructor
  · rintro ⟨v, hv, h⟩
    rcases v with r' | s
    · by_cases hs : saturated b.off (Sum.inl r')
      · simp [hs] at h
      · simp [hs] at h; subst h; exact ⟨hv, hs⟩
    · simp at h
  · rintro ⟨hv, hs⟩
    exact ⟨Sum.inl r, hv, by simp [hs]⟩

theorem freeRequests_congr {b c : View} (h1 : b.inserted = c.inserted) (h2 : b.off = c.off) :
    b.freeRequests = c.freeRequests := by
  ext r; rw [mem_freeRequests, mem_freeRequests, h1, h2]

theorem mem_choices (γ : ℝ) (b : View) (e : EventChoice) :
    e ∈ choices γ b ↔ (∃ v, v ∈ b.visible ∧ v ∉ b.inserted ∧ e = .arrival v) ∨
      (∃ r, r ∈ b.freeRequests ∧ b.ready γ r ∧ e = .augmentation r) := by
  unfold choices
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_filter]
  constructor
  · rintro (⟨v, ⟨h1, h2⟩, rfl⟩ | ⟨r, ⟨h1, h2⟩, rfl⟩)
    · exact Or.inl ⟨v, h1, h2, rfl⟩
    · exact Or.inr ⟨r, h1, h2, rfl⟩
  · rintro (⟨v, h1, h2, rfl⟩ | ⟨r, h1, h2, rfl⟩)
    · exact Or.inl ⟨v, ⟨h1, h2⟩, rfl⟩
    · exact Or.inr ⟨r, ⟨h1, h2⟩, rfl⟩


theorem aug_of_minimumPaths {A : Finset Vertex} {D : Edge → ℝ} {γ : ℝ} {M : Matching} {r : ℕ}
    {P : List Vertex} (h : P ∈ minimumPaths A D γ M r) : Augmenting A M r P := by
  unfold minimumPaths augmentingPaths at h
  simp only [Finset.mem_filter] at h
  exact h.1.2

theorem mem_arrived (I : Input X) (c : ℝ) (v : Vertex) :
    v ∈ I.arrived c ↔ v ∈ I.items ∧ I.arrival v ≤ c := by
  unfold Input.arrived; simp

theorem arrived_mono (I : Input X) {c d : ℝ} (h : c ≤ d) : I.arrived c ⊆ I.arrived d := by
  intro v hv; rw [mem_arrived] at hv ⊢; exact ⟨hv.1, hv.2.trans h⟩

theorem reveal_edgeTA (I : Input X) (c : View) (e : Edge)
    (h1 : Sum.inl e.1 ∈ I.arrived c.clock) (h2 : Sum.inr e.2 ∈ I.arrived c.clock) :
    (reveal I c).edgeTA e = edgeDistance I e := by
  simp [View.edgeTA, reveal, h1, h2, edgeDistance, taDistance]

theorem reveal_arrival (I : Input X) (c : View) (v : Vertex) (h : v ∈ I.arrived c.clock) :
    (reveal I c).arrival v = I.arrival v := by
  simp [reveal, h]

theorem prepared_fields (I : Input X) (γ : ℝ) (b : View) :
    (prepared I γ b).inserted = b.inserted ∧ (prepared I γ b).off = b.off ∧
    (prepared I γ b).output = b.output ∧ (prepared I γ b).cache = b.cache := by
  unfold prepared
  simp only
  split_ifs
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem ready_reveal (I : Input X) (γ : ℝ) (hγ : 0 < γ) (c : View) (r : ℕ) (P : List Vertex)
    (hr : r ∈ c.freeRequests) (hc : c.cache r = some P)
    (hE : ∀ e ∈ pathEdges P, Sum.inl e.1 ∈ I.arrived c.clock ∧ Sum.inr e.2 ∈ I.arrived c.clock)
    (hrA : Sum.inl r ∈ I.arrived c.clock)
    (hle : I.arrival (Sum.inl r) + netCost (edgeDistance I) γ c.off P / γ ≤ c.clock) :
    (reveal I c).ready γ r := by
  refine ⟨(freeRequests_congr rfl rfl) ▸ hr, ?_⟩
  unfold View.phi
  have hc' : (reveal I c).cache r = some P := hc
  rw [hc']
  simp only
  have hN : netCost (reveal I c).edgeTA γ (reveal I c).off P = netCost (edgeDistance I) γ c.off P :=
    netCost_congr (fun e he => reveal_edgeTA I c e (hE e he).1 (hE e he).2)
  rw [hN, reveal_arrival I c _ hrA, WithTop.coe_le_coe]
  show netCost (edgeDistance I) γ c.off P ≤ γ * (c.clock - I.arrival (Sum.inl r))
  have h1 : netCost (edgeDistance I) γ c.off P / γ ≤ c.clock - I.arrival (Sum.inl r) := by linarith
  rw [div_le_iff₀ hγ] at h1
  linarith

theorem choices_prepared_nonempty (I : Input X) (γ : ℝ) (hγ : 0 < γ) (b : View)
    (hC : CacheValid γ b) (hins : ∀ v ∈ b.inserted, v ∈ I.items ∧ I.arrival v ≤ b.clock)
    (hnh : ¬ halted I γ b) : (choices γ (prepared I γ b)).Nonempty := by
  have hinsA : ∀ v ∈ b.inserted, v ∈ I.arrived b.clock := fun v hv =>
    (mem_arrived I _ v).2 (hins v hv)
  unfold prepared
  simp only
  by_cases hne : (choices γ (reveal I b)).Nonempty
  · rw [if_pos hne]; exact hne
  rw [if_neg hne]
  have hnt : nextTime I γ (reveal I b) ≠ ⊤ := fun h =>
    hnh ⟨Finset.not_nonempty_iff_eq_empty.mp hne, h⟩
  split
  next ht => exact absurd ht hnt
  next t ht =>
    have hmono : I.arrived b.clock ⊆ I.arrived (max (reveal I b).clock t) :=
      arrived_mono I (le_max_left _ _)
    unfold nextTime at ht
    rcases min_choice (nextArrival I (reveal I b)) (nextAlarm γ (reveal I b)) with h | h <;>
      rw [h] at ht
    · unfold nextArrival at ht
      by_cases hs : (I.items \ (reveal I b).visible).Nonempty
      · obtain ⟨v, hv, hinf⟩ := Finset.exists_mem_eq_inf _ hs (fun v => (I.arrival v : WithTop ℝ))
        rw [hinf] at ht
        have ht2 : I.arrival v = t := WithTop.coe_injective ht
        rw [Finset.mem_sdiff] at hv
        refine ⟨.arrival v, (mem_choices γ _ _).2 (Or.inl ⟨v, ?_, ?_, rfl⟩)⟩
        · show v ∈ I.arrived (max (reveal I b).clock t)
          rw [mem_arrived]; exact ⟨hv.1, ht2 ▸ le_max_right _ _⟩
        · intro hv'
          exact hv.2 (hinsA v hv')
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs] at ht
        simp at ht
    · unfold nextAlarm at ht
      by_cases hs : (reveal I b).freeRequests.Nonempty
      · obtain ⟨r, hr, hinf⟩ := Finset.exists_mem_eq_inf _ hs ((reveal I b).readyTime γ)
        rw [hinf] at ht
        unfold View.readyTime at ht
        have hr' : r ∈ b.freeRequests := (freeRequests_congr rfl rfl) ▸ hr
        cases hc : b.cache r with
        | none =>
          have : (reveal I b).cache r = none := hc
          rw [this] at ht; simp at ht
        | some P =>
          have hc' : (reveal I b).cache r = some P := hc
          rw [hc'] at ht
          simp only at ht
          replace ht := WithTop.coe_injective ht
          have hA := aug_of_minimumPaths ((hC r hr').2 P hc)
          have hrins : Sum.inl r ∈ b.inserted := ((mem_freeRequests b r).1 hr').1
          have hE : ∀ e ∈ pathEdges P, Sum.inl e.1 ∈ I.arrived b.clock ∧
              Sum.inr e.2 ∈ I.arrived b.clock := fun e he =>
            let h := pathEdges_mem hA.2.2.2.2.1 he
            ⟨hinsA _ h.1, hinsA _ h.2⟩
          have hN1 : netCost (reveal I b).edgeTA γ (reveal I b).off P =
              netCost (edgeDistance I) γ b.off P :=
            netCost_congr (fun e he => reveal_edgeTA I b e (hE e he).1 (hE e he).2)
          have ha1 : (reveal I b).arrival (Sum.inl r) = I.arrival (Sum.inl r) :=
            reveal_arrival I b _ (hinsA _ hrins)
          rw [hN1, ha1] at ht
          refine ⟨.augmentation r, (mem_choices γ _ _).2 (Or.inr ⟨r, ?_, ?_, rfl⟩)⟩
          · exact (freeRequests_congr rfl rfl) ▸ hr'
          · refine ready_reveal I γ hγ _ r P ((freeRequests_congr rfl rfl) ▸ hr') hc
              (fun e he => ⟨hmono (hE e he).1, hmono (hE e he).2⟩) (hmono (hinsA _ hrins)) ?_
            show I.arrival (Sum.inl r) + netCost (edgeDistance I) γ b.off P / γ ≤ max b.clock t
            rw [ht]; exact le_max_right _ _
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs] at ht
        simp at ht

theorem applyEvent_progress (γ : ℝ) (tie : TieRule) (h : List View) (p : View)
    (hC : ∀ r ∈ p.freeRequests, ∀ P, p.cache r = some P → Augmenting p.inserted p.off r P)
    (e : EventChoice) (he : e ∈ choices γ p) :
    p.inserted ⊂ (applyEvent γ tie h p e).inserted ∨
      (p.inserted = (applyEvent γ tie h p e).inserted ∧
        p.output.length < (applyEvent γ tie h p e).output.length) := by
  rcases (mem_choices γ p e).1 he with ⟨v, _, hni, rfl⟩ | ⟨r, hr, hrd, rfl⟩
  · refine Or.inl ?_
    rcases v with r | s
    · exact Finset.ssubset_insert hni
    · exact Finset.ssubset_insert hni
  · cases hc : p.cache r with
    | none =>
      have := hrd.2
      unfold View.phi at this
      rw [hc] at this
      exact absurd (top_le_iff.mp this) WithTop.coe_ne_top
    | some P =>
      have hA := hC r hr P hc
      obtain ⟨s, hs, _⟩ := hA.2.2.2.1
      have ht : terminal P = some s := by simp [terminal, hs]
      refine Or.inr ?_
      simp only [applyEvent, hc, ht]
      exact ⟨rfl, by simp [recache]⟩


theorem step_progress (I : Input X) (γ : ℝ) (hγ : 0 < γ) (tie : TieRule) (h : List View)
    (b : View) (hC : CacheValid γ b)
    (hins : ∀ v ∈ b.inserted, v ∈ I.items ∧ I.arrival v ≤ b.clock)
    (hnh : ¬ halted I γ b) :
    b.inserted ⊂ (step I γ tie h b).inserted ∨
      (b.inserted = (step I γ tie h b).inserted ∧
        b.output.length < (step I γ tie h b).output.length) := by
  have hne := choices_prepared_nonempty I γ hγ b hC hins hnh
  obtain ⟨h1, h2, h3, h4⟩ := prepared_fields I γ b
  unfold step
  simp only
  rw [dif_pos hne]
  have := applyEvent_progress γ tie h (prepared I γ b) ?_ _ (tie.event h (prepared I γ b) _ hne).2
  · rw [h1, h3] at this; exact this
  · intro r hr P hc
    rw [freeRequests_congr h1 h2] at hr
    rw [h4] at hc
    rw [h1, h2]
    exact aug_of_minimumPaths ((hC r hr).2 P hc)

theorem state_succ (I : Input X) (γ : ℝ) (tie : TieRule) (n : ℕ)
    (h : ¬ halted I γ (state I γ tie n)) :
    state I γ tie (n + 1) = step I γ tie (history I γ tie n) (state I γ tie n) := by
  unfold state at h ⊢
  simp only [history]
  rw [if_neg h]
  simp

theorem state_succ_halted (I : Input X) (γ : ℝ) (tie : TieRule) (n : ℕ)
    (h : halted I γ (state I γ tie n)) :
    state I γ tie (n + 1) = state I γ tie n := by
  unfold state at h ⊢
  simp only [history]
  rw [if_pos h]

theorem output_length_le (I : Input X) (b : View) (hV : StateValid I b) :
    b.output.length ≤ I.requests.card := by
  have hnd := hV.2.2.2.2.2.1
  rw [← List.length_map (f := MatchEvent.request), ← List.toFinset_card_of_nodup hnd]
  apply Finset.card_le_card
  intro x hx
  rw [List.mem_toFinset, List.mem_map] at hx
  obtain ⟨e, he, rfl⟩ := hx
  have hm := hV.2.2.2.2.1
  exact (hm.1 (e.request, e.server) (by simp [eventEdges]; exact ⟨e, he, rfl, rfl⟩)).2.1

theorem halts (I : Input X) (γ : ℝ) (hγ : 1 < γ) (tie : TieRule) :
    ∃ n, halted I γ (state I γ tie n) := by
  by_contra hne
  push Not at hne
  let μ : ℕ → ℕ := fun n => (I.items \ (state I γ tie n).inserted).card +
    (I.requests.card - (state I γ tie n).output.length)
  have key : ∀ n, μ (n + 1) < μ n := by
    intro n
    obtain ⟨hV, hC, hD, -, -, hpre⟩ := Proof.engine_inv I γ hγ tie n
    obtain ⟨hV', -, -, -, -, -⟩ := Proof.engine_inv I γ hγ tie (n + 1)
    have hins : ∀ v ∈ (state I γ tie n).inserted, v ∈ I.items ∧ I.arrival v ≤ (state I γ tie n).clock :=
      fun v hv => ⟨hV.2.1 (hV.1 hv), (hD v hv).1⟩
    have hsub : (state I γ tie n).inserted ⊆ I.items := hV.1.trans hV.2.1
    have hsub' : (state I γ tie (n + 1)).inserted ⊆ I.items := hV'.1.trans hV'.2.1
    have hl := output_length_le I _ hV'
    have hlen := hpre.length_le
    have hc1 := Finset.card_sdiff_add_card_eq_card hsub
    have hc2 := Finset.card_sdiff_add_card_eq_card hsub'
    have hp := step_progress I γ (by linarith) tie (history I γ tie n) _ hC hins (hne n)
    rw [← state_succ I γ tie n (hne n)] at hp
    show (I.items \ (state I γ tie (n + 1)).inserted).card +
        (I.requests.card - (state I γ tie (n + 1)).output.length) <
      (I.items \ (state I γ tie n).inserted).card +
        (I.requests.card - (state I γ tie n).output.length)
    rcases hp with hp | ⟨hp, hp2⟩
    · have h3 := Finset.card_lt_card hp
      have h4 : I.requests.card - (state I γ tie (n + 1)).output.length ≤
          I.requests.card - (state I γ tie n).output.length := Nat.sub_le_sub_left hlen _
      have h5 : (I.items \ (state I γ tie (n + 1)).inserted).card <
          (I.items \ (state I γ tie n).inserted).card := by omega
      exact Nat.add_lt_add_of_lt_of_le h5 h4
    · rw [← hp]
      have : I.requests.card - (state I γ tie (n + 1)).output.length <
          I.requests.card - (state I γ tie n).output.length :=
        Nat.sub_lt_sub_left (lt_of_lt_of_le hp2 hl) hp2
      exact Nat.add_lt_add_left this _
  have hle : ∀ n, μ n + n ≤ μ 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => have := key n; omega
  have := hle (μ 0 + 1)
  omega


theorem exists_free_server (R S : Finset ℕ) (M : Matching) (hM : IsMatching R S M)
    (hcard : R.card = S.card) (r : ℕ) (hr : r ∈ R) (hfree : r ∉ M.image Prod.fst) :
    ∃ s ∈ S, s ∉ M.image Prod.snd := by
  have h1 : (M.image Prod.fst).card = M.card :=
    Finset.card_image_of_injOn (fun e he e' he' h => hM.2.1 e he e' he' h)
  have h2 : (M.image Prod.snd).card = M.card :=
    Finset.card_image_of_injOn (fun e he e' he' h => hM.2.2 e he e' he' h)
  have hsub : M.image Prod.fst ⊂ R := by
    refine ⟨?_, fun h => hfree (h hr)⟩
    intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    exact (hM.1 e he).2.1
  have hlt := Finset.card_lt_card hsub
  by_contra hne
  push Not at hne
  have := Finset.card_le_card (fun s hs => hne s hs)
  omega

theorem pair_mem_lists (A : Finset Vertex) (x y : Vertex) (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) :
    [x, y] ∈ listsUpTo A A.card := by
  have h2 : 2 ≤ A.card := by
    have := Finset.card_le_card (show ({x, y} : Finset Vertex) ⊆ A by
      intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
    rwa [Finset.card_pair hxy] at this
  obtain ⟨k, hk⟩ : ∃ k, A.card = k + 2 := ⟨A.card - 2, by omega⟩
  rw [hk]
  have hnil : [] ∈ listsUpTo A k := by
    cases k with
    | zero => simp [listsUpTo]
    | succ k => simp [listsUpTo]
  simp only [listsUpTo, Finset.mem_union, Finset.mem_image, Finset.mem_product]
  refine Or.inr ⟨(x, [y]), ⟨hx, Or.inr ⟨(y, []), ⟨hy, hnil⟩, rfl⟩⟩, rfl⟩

theorem final_feasible (I : Input X) (γ : ℝ) (b : View) (hV : StateValid I b)
    (hC : CacheValid γ b) (hh : halted I γ b) : FeasibleOutput I b.output := by
  obtain ⟨hch, hnt⟩ := hh
  unfold nextTime at hnt
  obtain ⟨hA, hAl⟩ := min_eq_top.mp hnt
  have hall : I.items ⊆ b.inserted := by
    intro v hv
    by_contra hvn
    have hvis : v ∈ (reveal I b).visible := by
      by_contra hvis'
      unfold nextArrival at hA
      rw [Finset.inf_eq_top_iff] at hA
      exact WithTop.coe_ne_top (hA v (Finset.mem_sdiff.2 ⟨hv, hvis'⟩))
    have : EventChoice.arrival v ∈ choices γ (reveal I b) :=
      (mem_choices γ _ _).2 (Or.inl ⟨v, hvis, hvn, rfl⟩)
    rw [hch] at this; simp at this
  have hM := hV.2.2.1
  have hnofree : ∀ r, r ∉ b.freeRequests := by
    intro r hr
    have hr' : r ∈ (reveal I b).freeRequests := (freeRequests_congr rfl rfl) ▸ hr
    have hcache : b.cache r = none := by
      unfold nextAlarm at hAl
      rw [Finset.inf_eq_top_iff] at hAl
      have := hAl r hr'
      unfold View.readyTime at this
      cases hc : b.cache r with
      | none => rfl
      | some P =>
        have hc' : (reveal I b).cache r = some P := hc
        rw [hc'] at this
        exact absurd this WithTop.coe_ne_top
    have hempty := ((hC r hr).1).1 hcache
    obtain ⟨hrins, hrfree⟩ := (mem_freeRequests b r).1 hr
    have hrR : r ∈ I.requests := by
      have := hV.2.1 (hV.1 hrins)
      simpa [Input.items] using this
    have hrf : r ∉ b.off.image Prod.fst := hrfree
    obtain ⟨s, hs, hsf⟩ := exists_free_server _ _ _ hM I.balanced r hrR hrf
    have hsins : (Sum.inr s : Vertex) ∈ b.inserted := hall (by simp [Input.items, hs])
    have hmem : [Sum.inl r, Sum.inr s] ∈ augmentingPaths b.inserted b.off r := by
      unfold augmentingPaths
      rw [Finset.mem_filter]
      refine ⟨pair_mem_lists _ _ _ hrins hsins (by simp), ?_⟩
      refine ⟨by simp, rfl, hrfree, ⟨s, rfl, hsf⟩, ?_, by simp⟩
      rw [List.isChain_cons_cons]
      refine ⟨⟨hrins, hsins, ?_⟩, List.isChain_singleton _⟩
      intro hrs
      exact hrf (Finset.mem_image.mpr ⟨(r, s), hrs, rfl⟩)
    rw [hempty] at hmem
    simp at hmem
  have hsat := hV.2.2.2.2.2.2.2.1
  have hR : ∀ r ∈ I.requests, r ∈ b.off.image Prod.fst := by
    intro r hr
    have hins : (Sum.inl r : Vertex) ∈ b.inserted := hall (by simp [Input.items, hr])
    by_contra hn
    exact hnofree r ((mem_freeRequests b r).2 ⟨hins, hn⟩)
  have hRe : b.off.image Prod.fst = I.requests := by
    apply Finset.Subset.antisymm _ hR
    intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    exact (hM.1 e he).2.1
  have hSe : b.off.image Prod.snd = I.servers := by
    have h1 : (b.off.image Prod.fst).card = b.off.card :=
      Finset.card_image_of_injOn (fun e he e' he' h => hM.2.1 e he e' he' h)
    have h2 : (b.off.image Prod.snd).card = b.off.card :=
      Finset.card_image_of_injOn (fun e he e' he' h => hM.2.2 e he e' he' h)
    have hsub : b.off.image Prod.snd ⊆ I.servers := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      exact (hM.1 e he).2.2
    apply Finset.eq_of_subset_of_card_le hsub
    rw [h2, ← h1, hRe, I.balanced]
  have hEM := hV.2.2.2.2.1
  refine ⟨⟨hEM, ?_, ?_⟩, hV.2.2.2.2.2.1, hV.2.2.2.2.2.2.1, hV.2.2.2.2.2.2.2.2⟩
  · apply Finset.Subset.antisymm
    · intro x hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      exact (hEM.1 e he).2.1
    · intro r hr
      have : saturated b.off (Sum.inl r) := hR r hr
      exact (hsat _).1 this
  · apply Finset.Subset.antisymm
    · intro x hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      exact (hEM.1 e he).2.2
    · intro s hs
      have : saturated b.off (Sum.inr s) := by
        show s ∈ b.off.image Prod.snd
        rw [hSe]; exact hs
      exact (hsat _).1 this

theorem history_unique (I : Input X) (γ : ℝ) (tie : TieRule) (H : ℕ → List View)
    (hH : FollowsRun I γ tie H) : H = history I γ tie := by
  obtain ⟨h0, hs⟩ := hH
  funext n
  induction n with
  | zero => rw [h0]; rfl
  | succ n ih =>
    have := hs n
    simp only at this
    rw [this, ih]
    simp only [history]

theorem exec_correct_aux (I : Input X) (γ : ℝ) (hγ : 1 < γ) (tie : TieRule) :
    ExecutionCorrect I γ tie := by
  have hh := halts I γ hγ tie
  refine ⟨hh, ?_, fun n => ⟨(Proof.engine_inv I γ hγ tie n).1, (Proof.engine_inv I γ hγ tie n).2.1⟩,
    fun n => (Proof.engine_inv I γ hγ tie n).2.2.2.2.2,
    fun n => (Proof.engine_inv I γ hγ tie n).2.2.2.2.1, history_unique I γ tie⟩
  have hstop : stopIndex I γ tie = Nat.find hh := by unfold stopIndex; rw [dif_pos hh]
  have hspec : halted I γ (state I γ tie (stopIndex I γ tie)) := hstop ▸ Nat.find_spec hh
  show FeasibleOutput I (state I γ tie (stopIndex I γ tie)).output
  obtain ⟨hV, hC, -⟩ := Proof.engine_inv I γ hγ tie (stopIndex I γ tie)
  exact final_feasible I γ _ hV hC hspec

end BipartiteVRM.Competitive.EXEC

open BipartiteVRM.Competitive

theorem solution {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (hγ : 1 < γ)
    (tie : TieRule) : ExecutionCorrect I γ tie :=
  BipartiteVRM.Competitive.EXEC.exec_correct_aux I γ hγ tie

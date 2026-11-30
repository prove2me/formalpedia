-- Prove2me | solution 1 for BatchMaxService.Metric.normalized_schedule
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:03:01.479118+00:00
-- url     : https://prove2.me/submissions/4c9da07c-9d1f-453e-8790-34d724b1048e

import Definitions.hex_cc.hex_41.Def_BatchMaxService_Metric_RequestInput
open BatchMaxService.Metric
namespace NormN
variable {n : ℕ}
theorem fmax_ge_init : ∀ (l : List ℝ) (a : ℝ), a ≤ l.foldl max a
  | [], a => le_rfl
  | x :: xs, a => le_trans (le_max_left a x) (fmax_ge_init xs (max a x))
theorem fmax_ge_mem : ∀ (l : List ℝ) (a x : ℝ), x ∈ l → x ≤ l.foldl max a
  | [], _, _, h => by simp at h
  | y :: ys, a, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact le_trans (le_max_right a x) (fmax_ge_init ys _)
    · exact fmax_ge_mem ys _ x h
theorem fmax_le : ∀ (l : List ℝ) (a D : ℝ), a ≤ D → (∀ x ∈ l, x ≤ D) → l.foldl max a ≤ D
  | [], _, _, ha, _ => ha
  | y :: ys, a, D, ha, h => fmax_le ys _ D (max_le ha (h y (by simp)))
      (fun x hx => h x (List.mem_cons_of_mem _ hx))
theorem bd_nonneg (I : RequestInput n) (e : ServiceEvent n) : 0 ≤ batchDelay I e :=
  fmax_ge_init _ 0
theorem bd_ge (I : RequestInput n) (e : ServiceEvent n) (q : ℕ) (hq : q ∈ e.batch) :
    e.time - I.arrival q ≤ batchDelay I e :=
  fmax_ge_mem _ 0 _ (List.mem_map.2 ⟨q, Finset.mem_toList.2 hq, rfl⟩)
theorem bd_le (I : RequestInput n) (e : ServiceEvent n) (D : ℝ) (hD : 0 ≤ D)
    (h : ∀ q ∈ e.batch, e.time - I.arrival q ≤ D) : batchDelay I e ≤ D := by
  apply fmax_le _ 0 D hD
  intro x hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
  exact h q (Finset.mem_toList.1 hq)
theorem merge_delay (I : RequestInput n) (e f : ServiceEvent n) (w : List (Fin n))
    (hB : ∀ q ∈ e.batch, I.arrival q ≤ e.time) (htu : e.time ≤ f.time)
    (hc : e.batch = ∅ ∨ ∃ q ∈ f.batch, I.arrival q ≤ e.time) :
    batchDelay I ⟨f.time, w, e.batch ∪ f.batch⟩ ≤ batchDelay I e + batchDelay I f := by
  apply bd_le _ _ _ (add_nonneg (bd_nonneg I e) (bd_nonneg I f))
  intro q hq
  rcases Finset.mem_union.1 hq with hq | hq
  · rcases hc with hc | ⟨q', hq', hq't⟩
    · rw [hc] at hq; simp at hq
    · have h1 := bd_ge I e q hq
      have h2 := bd_ge I f q' hq'
      simp only
      linarith
  · have h1 := bd_ge I f q hq
    have h2 := bd_nonneg I e
    simp only
    linarith
variable [MetricSpace (Fin n)]
theorem wl_nil : walkLength ([] : List (Fin n)) = 0 := by simp [walkLength]
theorem wl_single (x : Fin n) : walkLength [x] = 0 := by simp [walkLength]
theorem wl_cons2 (x y : Fin n) (l : List (Fin n)) :
    walkLength (x :: y :: l) = dist x y + walkLength (y :: l) := by
  simp [walkLength, List.zip_cons_cons]
theorem wl_nonneg (w : List (Fin n)) : 0 ≤ walkLength w := by
  unfold walkLength
  apply List.sum_nonneg
  intro x hx
  obtain ⟨uv, -, rfl⟩ := List.mem_map.1 hx
  exact dist_nonneg
theorem wl_append : ∀ (w w' : List (Fin n)), w ≠ [] → w'.head? = w.getLast? →
    walkLength (w ++ w'.tail) = walkLength w + walkLength w'
  | [], _, h, _ => absurd rfl h
  | [x], w', _, h => by
    cases w' with
    | nil => simp at h
    | cons y t =>
      simp at h
      subst h
      simp [wl_single]
  | x :: y :: l, w', _, h => by
    have h' : w'.head? = (y :: l).getLast? := by
      rw [h]; simp [List.getLast?_cons_cons]
    have ih := wl_append (y :: l) w' (by simp) h'
    show walkLength (x :: y :: (l ++ w'.tail)) = _
    rw [wl_cons2, wl_cons2]
    have : y :: (l ++ w'.tail) = (y :: l) ++ w'.tail := rfl
    rw [this, ih]; ring
theorem last_merge {α : Type} (w w' : List α) (hw : w ≠ []) (h : w'.head? = w.getLast?) :
    (w ++ w'.tail).getLast? = w'.getLast? := by
  cases w' with
  | nil =>
    simp at h
    exact absurd (List.getLast?_eq_none_iff.1 h.symm) hw
  | cons y t =>
    cases t with
    | nil => simp at h ⊢; exact h.symm
    | cons z u =>
      simp only [List.tail_cons, List.getLast?_append]
      rw [List.getLast?_eq_getLast (by simp : (z :: u) ≠ []),
        List.getLast?_eq_getLast (by simp : (y :: z :: u) ≠ [])]
      simp
theorem mem_merge {α : Type} (w w' : List α) (h : w'.head? = w.getLast?) (z : α) (hz : z ∈ w') :
    z ∈ w ++ w'.tail := by
  cases w' with
  | nil => simp at hz
  | cons y t =>
    rcases List.mem_cons.1 hz with rfl | hz
    · simp at h
      exact List.mem_append_left _ (List.mem_of_getLast? h.symm)
    · exact List.mem_append_right _ hz
theorem movement_nonneg (σ : Schedule n) : 0 ≤ movement σ := by
  unfold movement
  apply List.sum_nonneg
  intro x hx
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
  exact wl_nonneg _
theorem delay_nonneg (I : RequestInput n) (σ : Schedule n) : 0 ≤ delay I σ := by
  unfold delay
  apply List.sum_nonneg
  intro x hx
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
  exact bd_nonneg _ _
theorem mov_cons (e : ServiceEvent n) (l : Schedule n) :
    movement (e :: l) = walkLength e.walk + movement l := by simp [movement]
theorem delay_cons (I : RequestInput n) (e : ServiceEvent n) (l : Schedule n) :
    delay I (e :: l) = batchDelay I e + delay I l := by simp [delay]
theorem memU : ∀ (l : Schedule n) (acc : Finset ℕ) (q : ℕ),
    q ∈ (l.map ServiceEvent.batch).foldl (· ∪ ·) acc ↔ q ∈ acc ∨ ∃ g ∈ l, q ∈ g.batch
  | [], acc, q => by simp
  | e :: l, acc, q => by
    rw [List.map_cons, List.foldl_cons, memU l _ q]
    simp only [Finset.mem_union, List.mem_cons, exists_eq_or_imp]
    tauto
theorem pairwise_or {α : Type} (R : α → α → Prop) : ∀ (l : List α), l.Pairwise R →
    ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b ∨ R b a
  | [], _, a, ha, _, _, _ => by simp at ha
  | x :: xs, h, a, ha, b, hb, hab => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 ha with hax | ha
    · rcases List.mem_cons.1 hb with hbx | hb
      · exact absurd (hax.trans hbx.symm) hab
      · rw [hax]; exact Or.inl (h.1 b hb)
    · rcases List.mem_cons.1 hb with hbx | hb
      · rw [hbx]; exact Or.inr (h.1 a ha)
      · exact pairwise_or R xs h.2 a ha b hb hab
theorem exists_sep (I : RequestInput n) : ∀ (σ : Schedule n) (s : Fin n) (t0 : ℝ), follows s t0 σ →
    (∀ e ∈ σ, ∀ q ∈ e.batch, q ∈ I.ids ∧ I.arrival q ≤ e.time ∧ I.location q ∈ e.walk) →
    σ.Pairwise (fun e f => Disjoint e.batch f.batch) →
    ∃ τ : Schedule n, follows s t0 τ ∧
      (∀ e ∈ τ, ∀ q ∈ e.batch, q ∈ I.ids ∧ I.arrival q ≤ e.time ∧ I.location q ∈ e.walk) ∧
      τ.Pairwise (fun e f => Disjoint e.batch f.batch) ∧
      (∀ q, (∃ g ∈ τ, q ∈ g.batch) ↔ (∃ g ∈ σ, q ∈ g.batch)) ∧
      (∀ g ∈ τ, g.batch.Nonempty) ∧
      τ.Pairwise (fun e f => ∀ q ∈ f.batch, e.time < I.arrival q) ∧
      movement τ ≤ movement σ ∧ delay I τ ≤ delay I σ
  | [], s, t0, _, _, _ => ⟨[], trivial, by simp, List.Pairwise.nil, by simp, by simp,
      List.Pairwise.nil, le_rfl, le_rfl⟩
  | e :: rest, s, t0, hf, hb, hp => by
    classical
    obtain ⟨ht0, hhead, hfr⟩ := hf
    rw [List.pairwise_cons] at hp
    obtain ⟨τ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_sep I rest _ _ hfr
      (fun g hg => hb g (List.mem_cons_of_mem _ hg)) hp.2
    have hwne : e.walk ≠ [] := by intro h; rw [h] at hhead; simp at hhead
    set x := e.walk.getLast?.getD s with hx
    have hlast : e.walk.getLast? = some x := by
      rw [hx]
      cases h : e.walk.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.1 h) hwne
      | some y => rfl
    have hbe := hb e (by simp)
    have hdisjτ : ∀ g ∈ τ, Disjoint e.batch g.batch := by
      intro g hg
      rw [Finset.disjoint_left]
      intro q hqe hqg
      obtain ⟨g', hg', hqg'⟩ := (h4 q).1 ⟨g, hg, hqg⟩
      exact Finset.disjoint_left.1 (hp.1 g' hg') hqe hqg'
    have hmov_e := wl_nonneg e.walk
    have hdel_e := bd_nonneg I e
    cases τ with
    | nil =>
      have hmnil : movement ([] : Schedule n) = 0 := by simp [movement]
      have hdnil : delay I ([] : Schedule n) = 0 := by simp [delay]
      have hm0 : (0 : ℝ) ≤ movement rest := by rw [← hmnil]; exact h7
      have hd0 : (0 : ℝ) ≤ delay I rest := by rw [← hdnil]; exact h8
      by_cases hB : e.batch = ∅
      · refine ⟨[], trivial, by simp, List.Pairwise.nil, ?_, by simp, List.Pairwise.nil, ?_, ?_⟩
        · intro q
          constructor
          · rintro ⟨g, hg, -⟩; simp at hg
          · rintro ⟨g, hg, hqg⟩
            rcases List.mem_cons.1 hg with rfl | hg
            · rw [hB] at hqg; simp at hqg
            · obtain ⟨g', hg', -⟩ := (h4 q).2 ⟨g, hg, hqg⟩; simp at hg'
        · rw [mov_cons, hmnil]; linarith
        · rw [delay_cons, hdnil]; linarith
      · refine ⟨[e], ⟨ht0, hhead, trivial⟩, ?_, by simp, ?_, ?_, by simp, ?_, ?_⟩
        · intro g hg; simp at hg; subst hg; exact hbe
        · intro q
          constructor
          · rintro ⟨g, hg, hq⟩; simp at hg; subst hg; exact ⟨g, by simp, hq⟩
          · rintro ⟨g, hg, hqg⟩
            rcases List.mem_cons.1 hg with rfl | hg
            · exact ⟨g, by simp, hqg⟩
            · obtain ⟨g', hg', -⟩ := (h4 q).2 ⟨g, hg, hqg⟩; simp at hg'
        · intro g hg; simp at hg; subst hg; exact Finset.nonempty_iff_ne_empty.2 hB
        · rw [mov_cons, mov_cons, hmnil]; linarith
        · rw [delay_cons, delay_cons, hdnil]; linarith
    | cons f τ' =>
      obtain ⟨htf, hfhead, hfτ'⟩ := h1
      have hfhead' : f.walk.head? = e.walk.getLast? := by rw [hfhead, hlast]
      have hfne : f.walk ≠ [] := by intro h; rw [h] at hfhead; simp at hfhead
      rw [List.pairwise_cons] at h3 h6
      have hbf := h2 f (by simp)
      by_cases hc : e.batch = ∅ ∨ ∃ q ∈ f.batch, I.arrival q ≤ e.time
      · 
        let m : ServiceEvent n := ⟨f.time, e.walk ++ f.walk.tail, e.batch ∪ f.batch⟩
        refine ⟨m :: τ', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · refine ⟨le_trans ht0 htf, ?_, ?_⟩
          · show (e.walk ++ f.walk.tail).head? = some s
            rw [List.head?_append, hhead]; rfl
          · have : m.walk.getLast?.getD s = f.walk.getLast?.getD x := by
              show (e.walk ++ f.walk.tail).getLast?.getD s = _
              rw [last_merge _ _ hwne hfhead']
              cases h : f.walk.getLast? with
              | none => exact absurd (List.getLast?_eq_none_iff.1 h) hfne
              | some y => rfl
            rw [this]; exact hfτ'
        · intro g hg q hq
          rcases List.mem_cons.1 hg with rfl | hg
          · rcases Finset.mem_union.1 hq with hq | hq
            · obtain ⟨a1, a2, a3⟩ := hbe q hq
              exact ⟨a1, le_trans a2 htf, List.mem_append_left _ a3⟩
            · obtain ⟨a1, a2, a3⟩ := hbf q hq
              exact ⟨a1, a2, mem_merge _ _ hfhead' _ a3⟩
          · exact h2 g (List.mem_cons_of_mem _ hg) q hq
        · rw [List.pairwise_cons]
          refine ⟨?_, h3.2⟩
          intro g hg
          exact Finset.disjoint_union_left.2 ⟨hdisjτ g (List.mem_cons_of_mem _ hg), h3.1 g hg⟩
        · intro q
          constructor
          · rintro ⟨g, hg, hqg⟩
            rcases List.mem_cons.1 hg with rfl | hg
            · rcases Finset.mem_union.1 hqg with hq | hq
              · exact ⟨e, by simp, hq⟩
              · obtain ⟨g', hg', hq'⟩ := (h4 q).1 ⟨f, by simp, hq⟩
                exact ⟨g', List.mem_cons_of_mem _ hg', hq'⟩
            · obtain ⟨g', hg', hq'⟩ := (h4 q).1 ⟨g, List.mem_cons_of_mem _ hg, hqg⟩
              exact ⟨g', List.mem_cons_of_mem _ hg', hq'⟩
          · rintro ⟨g, hg, hqg⟩
            rcases List.mem_cons.1 hg with rfl | hg
            · exact ⟨m, by simp, Finset.mem_union_left _ hqg⟩
            · obtain ⟨g', hg', hq'⟩ := (h4 q).2 ⟨g, hg, hqg⟩
              rcases List.mem_cons.1 hg' with rfl | hg'
              · exact ⟨m, by simp, Finset.mem_union_right _ hq'⟩
              · exact ⟨g', List.mem_cons_of_mem _ hg', hq'⟩
        · intro g hg
          rcases List.mem_cons.1 hg with rfl | hg
          · exact (h5 f (by simp)).mono Finset.subset_union_right
          · exact h5 g (List.mem_cons_of_mem _ hg)
        · rw [List.pairwise_cons]; exact ⟨h6.1, h6.2⟩
        · rw [mov_cons]
          have := wl_append _ _ hwne hfhead'
          rw [mov_cons] at h7 ⊢
          show walkLength (e.walk ++ f.walk.tail) + movement τ' ≤ _
          rw [this]; linarith
        · rw [delay_cons]
          rw [delay_cons] at h8 ⊢
          have := merge_delay I e f (e.walk ++ f.walk.tail) (fun q hq => (hbe q hq).2.1) htf hc
          linarith
      · 
        push Not at hc
        obtain ⟨hBne, hsep⟩ := hc
        refine ⟨e :: f :: τ', ⟨ht0, hhead, htf, hfhead, hfτ'⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro g hg q hq
          rcases List.mem_cons.1 hg with rfl | hg
          · exact hbe q hq
          · exact h2 g hg q hq
        · rw [List.pairwise_cons, List.pairwise_cons]
          exact ⟨hdisjτ, h3⟩
        · intro q
          constructor
          · rintro ⟨g, hg, hqg⟩
            rcases List.mem_cons.1 hg with rfl | hg
            · exact ⟨g, by simp, hqg⟩
            · obtain ⟨g', hg', hq'⟩ := (h4 q).1 ⟨g, hg, hqg⟩
              exact ⟨g', List.mem_cons_of_mem _ hg', hq'⟩
          · rintro ⟨g, hg, hqg⟩
            rcases List.mem_cons.1 hg with rfl | hg
            · exact ⟨g, by simp, hqg⟩
            · obtain ⟨g', hg', hq'⟩ := (h4 q).2 ⟨g, hg, hqg⟩
              exact ⟨g', List.mem_cons_of_mem _ hg', hq'⟩
        · intro g hg
          rcases List.mem_cons.1 hg with rfl | hg
          · exact hBne
          · exact h5 g hg
        · rw [List.pairwise_cons, List.pairwise_cons]
          refine ⟨?_, h6⟩
          intro g hg q hq
          rcases List.mem_cons.1 hg with rfl | hg
          · exact hsep q hq
          · exact lt_of_le_of_lt htf (h6.1 g hg q hq)
        · rw [mov_cons, mov_cons e rest]; linarith
        · rw [delay_cons, delay_cons I e rest]; linarith
noncomputable def retime (I : RequestInput n) (e : ServiceEvent n) : ServiceEvent n :=
  if h : e.batch.Nonempty then ⟨e.batch.sup' h I.arrival, e.walk, e.batch⟩ else e
theorem retime_walk (I : RequestInput n) (e : ServiceEvent n) : (retime I e).walk = e.walk := by
  unfold retime; split_ifs <;> rfl
theorem retime_batch (I : RequestInput n) (e : ServiceEvent n) : (retime I e).batch = e.batch := by
  unfold retime; split_ifs <;> rfl
theorem retime_time (I : RequestInput n) (e : ServiceEvent n) (h : e.batch.Nonempty) :
    (retime I e).time = e.batch.sup' h I.arrival := by
  unfold retime; rw [dif_pos h]
theorem retime_follows (I : RequestInput n) : ∀ (τ : Schedule n) (s : Fin n) (t lo : ℝ),
    follows s t τ → (∀ g ∈ τ, g.batch.Nonempty) →
    (∀ g ∈ τ, ∀ q ∈ g.batch, I.arrival q ≤ g.time) →
    τ.Pairwise (fun e f => ∀ q ∈ f.batch, e.time < I.arrival q) →
    (∀ g ∈ τ, ∀ q ∈ g.batch, lo ≤ I.arrival q) →
    follows s lo (τ.map (retime I))
  | [], _, _, _, _, _, _, _, _ => trivial
  | e :: rest, s, t, lo, hf, hne, harr, hsep, hlo => by
    obtain ⟨_, hhead, hfr⟩ := hf
    rw [List.pairwise_cons] at hsep
    have hne_e := hne e (by simp)
    refine ⟨?_, ?_, ?_⟩
    · rw [retime_time I e hne_e]
      obtain ⟨q, hq⟩ := hne_e
      exact le_trans (hlo e (by simp) q hq) (Finset.le_sup' I.arrival hq)
    · rw [retime_walk]; exact hhead
    · rw [retime_walk, retime_time I e hne_e]
      apply retime_follows I rest _ e.time _ hfr (fun g hg => hne g (List.mem_cons_of_mem _ hg))
        (fun g hg => harr g (List.mem_cons_of_mem _ hg)) hsep.2
      intro g hg q hq
      have h1 : e.batch.sup' hne_e I.arrival ≤ e.time :=
        Finset.sup'_le _ _ (fun r hr => harr e (by simp) r hr)
      exact le_trans h1 (le_of_lt (hsep.1 g hg q hq))
end NormN
open NormN in
theorem solution {n : ℕ} [MetricSpace (Fin n)] (I : RequestInput n)
    (σ : Schedule n) (hσ : Feasible I σ) :
    ∃ τ : Schedule n, Feasible I τ ∧ Normalized I τ ∧
      movement τ ≤ movement σ ∧ delay I τ ≤ delay I σ := by
  classical
  obtain ⟨hf, hb, hp, hu⟩ := hσ
  obtain ⟨τ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_sep I σ I.start 0 hf hb hp
  have hids : ∀ q, q ∈ I.ids ↔ ∃ g ∈ τ, q ∈ g.batch := by
    intro q
    rw [← hu, memU, h4]; simp
  have hharr : ∀ g ∈ τ, ∀ q ∈ g.batch, I.arrival q ≤ g.time := fun g hg q hq => (h2 g hg q hq).2.1
  have hbeta : ∀ g ∈ τ, ∀ (h : g.batch.Nonempty), g.batch.sup' h I.arrival ≤ g.time :=
    fun g hg h => Finset.sup'_le _ _ (fun r hr => hharr g hg r hr)
  refine ⟨τ.map (retime I), ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact retime_follows I τ I.start 0 0 h1 h5 hharr h6
      (fun g hg q hq => I.arrival_nonneg q (h2 g hg q hq).1)
  · intro e he q hq
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 he
    rw [retime_batch] at hq
    obtain ⟨a1, -, a3⟩ := h2 g hg q hq
    refine ⟨a1, ?_, by rw [retime_walk]; exact a3⟩
    rw [retime_time I g (h5 g hg)]
    exact Finset.le_sup' I.arrival hq
  · rw [List.pairwise_map]
    exact h3.imp (fun h => by rw [retime_batch, retime_batch]; exact h)
  · ext q
    rw [memU]
    simp only [Finset.notMem_empty, false_or, List.mem_map]
    rw [hids]
    constructor
    · rintro ⟨e, ⟨g, hg, rfl⟩, hq⟩
      rw [retime_batch] at hq; exact ⟨g, hg, hq⟩
    · rintro ⟨g, hg, hq⟩
      exact ⟨retime I g, ⟨g, hg, rfl⟩, by rw [retime_batch]; exact hq⟩
  · intro e he hne
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 he
    have hgne := h5 g hg
    rw [retime_batch]
    rw [retime_time I g hgne]
    refine ⟨?_, fun q hq => Finset.le_sup' I.arrival hq, ?_⟩
    · obtain ⟨q, hq, hq'⟩ := Finset.exists_mem_eq_sup' hgne I.arrival
      exact ⟨q, hq, hq'⟩
    · intro p hp q hq hpq hqt
      obtain ⟨g', hg', hqg'⟩ := (hids q).1 hq
      by_cases hgg : g = g'
      · subst hgg; exact hqg'
      · exfalso
        rcases pairwise_or _ τ h6 g hg g' hg' hgg with hs | hs
        · have := hs q hqg'
          have := hbeta g hg hgne
          linarith
        · have := hs p hp
          have := hharr g' hg' q hqg'
          linarith
  · refine le_trans (le_of_eq ?_) h7
    unfold movement
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro g _
    simp [retime_walk]
  · refine le_trans ?_ h8
    unfold delay
    rw [List.map_map]
    apply List.sum_le_sum
    intro g hg
    simp only [Function.comp]
    apply bd_le _ _ _ (bd_nonneg I g)
    intro q hq
    rw [retime_batch] at hq
    rw [retime_time I g (h5 g hg)]
    have := bd_ge I g q hq
    have := hbeta g hg (h5 g hg)
    linarith

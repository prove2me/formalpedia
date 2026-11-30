-- Prove2me | solution 1 for BipartiteVRM.Competitive.charging_identities
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:57:35.608836+00:00
-- url     : https://prove2.me/submissions/25169397-33d5-4060-bffc-8b041609b505

import Theorems.hex_66.hex_b7.Thm_BipartiteVRM_Competitive_Proof_stable_facts
import Theorems.hex_df.hex_31.Thm_BipartiteVRM_Competitive_Proof_walk_facts
import Theorems.hex_b7.hex_31.Thm_BipartiteVRM_Competitive_Proof_exec_correct
import Theorems.hex_af.hex_8e.Thm_BipartiteVRM_Competitive_Proof_engine_inv
import Theorems.hex_a9.hex_85.Thm_BipartiteVRM_Competitive_Proof_step_cases
import Theorems.hex_93.hex_9c.Thm_BipartiteVRM_Competitive_lemma_4_4

set_option autoImplicit false

open BipartiteVRM.Competitive MeasureTheory Classical

namespace OFFci

theorem measurable_of_profile (C : Finset ℝ) (f : ℝ → ℝ)
    (hf : ∀ t t' : ℝ, (∀ c ∈ C, (c ≤ t ↔ c ≤ t') ∧ (c = t ↔ c = t')) → f t = f t') :
    Measurable f := by
  classical
  let prof : ℝ → (C → Bool × Bool) := fun t c => (decide (c.1 ≤ t), decide (c.1 = t))
  have hprof : Measurable prof := by
    apply measurable_pi_lambda
    intro c
    apply Measurable.prodMk
    · apply measurable_to_bool
      have : (fun t : ℝ => decide (c.1 ≤ t)) ⁻¹' {true} = Set.Ici c.1 := by
        ext t; simp
      simpa [prof] using this ▸ measurableSet_Ici
    · apply measurable_to_bool
      have : (fun t : ℝ => decide (c.1 = t)) ⁻¹' {true} = {c.1} := by
        ext t; simp [eq_comm]
      simpa [prof] using this ▸ measurableSet_singleton c.1
  let g : (C → Bool × Bool) → ℝ := fun π =>
    if h : ∃ t, prof t = π then f (Classical.choose h) else 0
  have hfg : f = g ∘ prof := by
    funext t
    have h : ∃ t', prof t' = prof t := ⟨t, rfl⟩
    simp only [Function.comp, g, dif_pos h]
    symm
    apply hf
    intro c hc
    have := congrFun (Classical.choose_spec h) ⟨c, hc⟩
    simp only [prof, Prod.mk.injEq, decide_eq_decide] at this
    exact this
  rw [hfg]
  exact (measurable_of_countable g).comp hprof

theorem integrableOn_of_profile (C : Finset ℝ) (f : ℝ → ℝ) (K T : ℝ)
    (hf : ∀ t t' : ℝ, (∀ c ∈ C, (c ≤ t ↔ c ≤ t') ∧ (c = t ↔ c = t')) → f t = f t')
    (hK : ∀ t, |f t| ≤ K) (hT : ∀ t, T < t → f t = 0) :
    IntegrableOn f (Set.Ici (0 : ℝ)) := by
  have hm := measurable_of_profile C f hf
  have h1 : IntegrableOn f (Set.Icc 0 T) := by
    apply Measure.integrableOn_of_bounded (M := K)
    · simp
    · exact hm.aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun t => by simpa [Real.norm_eq_abs] using hK t)
  have h2 : IntegrableOn f (Set.Ioi T) := by
    apply (integrableOn_zero).congr_fun _ measurableSet_Ioi
    intro t ht; exact (hT t ht).symm
  apply (h1.union h2).mono_set
  intro t ht
  by_cases h : t ≤ T
  · exact Or.inl ⟨ht, h⟩
  · exact Or.inr (lt_of_not_ge h)

end OFFci

namespace OFFci

variable {X : Type*} [MetricSpace X]

theorem history_succ (I : Input X) (γ : ℝ) (tie : TieRule) (n : ℕ) :
    history I γ tie (n + 1) = if halted I γ (state I γ tie n) then history I γ tie n
      else history I γ tie n ++ [step I γ tie (history I γ tie n) (state I γ tie n)] := rfl

theorem state_zero (I : Input X) (γ : ℝ) (tie : TieRule) : state I γ tie 0 = initialView := by
  simp [state, history]

theorem state_succ_not_halted (I : Input X) (γ : ℝ) (tie : TieRule) (n : ℕ)
    (h : ¬ halted I γ (state I γ tie n)) :
    state I γ tie (n + 1) = step I γ tie (history I γ tie n) (state I γ tie n) := by
  show (history I γ tie (n + 1)).getLastD initialView = _
  rw [history_succ, if_neg h]; simp

theorem state_succ_halted (I : Input X) (γ : ℝ) (tie : TieRule) (n : ℕ)
    (h : halted I γ (state I γ tie n)) : state I γ tie (n + 1) = state I γ tie n := by
  show (history I γ tie (n + 1)).getLastD initialView = (history I γ tie n).getLastD initialView
  rw [history_succ, if_pos h]

theorem hist_mem (I : Input X) (γ : ℝ) (tie : TieRule) :
    ∀ n, ∀ b ∈ history I γ tie n, ∃ i ≤ n, b = state I γ tie i
  | 0, b, hb => by
    simp [history] at hb; exact ⟨0, le_refl _, by rw [hb, state_zero]⟩
  | n + 1, b, hb => by
    rw [history_succ] at hb
    by_cases h : halted I γ (state I γ tie n)
    · rw [if_pos h] at hb
      obtain ⟨i, hi, rfl⟩ := hist_mem I γ tie n b hb
      exact ⟨i, by omega, rfl⟩
    · rw [if_neg h, List.mem_append] at hb
      rcases hb with hb | hb
      · obtain ⟨i, hi, rfl⟩ := hist_mem I γ tie n b hb
        exact ⟨i, by omega, rfl⟩
      · simp at hb
        exact ⟨n + 1, le_refl _, by rw [hb, state_succ_not_halted I γ tie n h]⟩

theorem hist_prefix_succ (I : Input X) (γ : ℝ) (tie : TieRule) (n : ℕ) :
    history I γ tie n <+: history I γ tie (n + 1) := by
  rw [history_succ]
  split_ifs
  · exact List.prefix_refl _
  · exact List.prefix_append _ _

theorem hist_prefix (I : Input X) (γ : ℝ) (tie : TieRule) {i j : ℕ} (h : i ≤ j) :
    history I γ tie i <+: history I γ tie j := by
  induction j, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ k _ ih => exact ih.trans (hist_prefix_succ I γ tie k)

theorem hist_ne_nil (I : Input X) (γ : ℝ) (tie : TieRule) : ∀ n, history I γ tie n ≠ []
  | 0 => by simp [history]
  | n + 1 => by
    rw [history_succ]; split_ifs
    · exact hist_ne_nil I γ tie n
    · simp

theorem getLastD_mem_of_ne_nil {α : Type*} (l : List α) (d : α) (h : l ≠ []) :
    l.getLastD d ∈ l := by
  rcases List.eq_nil_or_concat l with h' | ⟨L', x, rfl⟩
  · exact absurd h' h
  · simp

theorem state_mem_hist (I : Input X) (γ : ℝ) (tie : TieRule) {j n : ℕ} (h : j ≤ n) :
    state I γ tie j ∈ history I γ tie n :=
  (hist_prefix I γ tie h).subset (getLastD_mem_of_ne_nil _ _ (hist_ne_nil I γ tie j))

def Rel (x y : View) : Prop := x.clock ≤ y.clock ∧ x.output <+: y.output

theorem state_mono (I : Input X) (γ : ℝ) (hγ : 1 < γ) (tie : TieRule) {i j : ℕ} (h : i ≤ j) :
    Rel (state I γ tie i) (state I γ tie j) := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨le_refl _, List.prefix_refl _⟩
  | succ k _ ih =>
    have hk := Proof.engine_inv I γ hγ tie k
    exact ⟨ih.1.trans hk.2.2.2.2.1, ih.2.trans hk.2.2.2.2.2⟩

theorem hist_pairwise (I : Input X) (γ : ℝ) (hγ : 1 < γ) (tie : TieRule) :
    ∀ n, (history I γ tie n).Pairwise Rel
  | 0 => by simp [history]
  | n + 1 => by
    rw [history_succ]
    by_cases h : halted I γ (state I γ tie n)
    · rw [if_pos h]; exact hist_pairwise I γ hγ tie n
    · rw [if_neg h, List.pairwise_append]
      refine ⟨hist_pairwise I γ hγ tie n, by simp, ?_⟩
      intro x hx y hy
      simp at hy; subst hy
      obtain ⟨i, hi, rfl⟩ := hist_mem I γ tie n x hx
      rw [← state_succ_not_halted I γ tie n h]
      exact state_mono I γ hγ tie (by omega)

theorem filter_getLastD_mem {α : Type*} (L : List α) (p : α → Bool) (d : α) :
    (L.filter p).getLastD d ∈ d :: L := by
  rcases List.eq_nil_or_concat (L.filter p) with h | ⟨L', x, hx⟩
  all_goals try rw [List.concat_eq_append] at hx
  · simp only [h, List.getLastD_nil, List.mem_cons, true_or]
  · have e : (L' ++ [x]).getLastD d = x := by simp [List.getLastD_eq_getLast?]
    rw [hx, e]
    have : x ∈ L.filter p := by rw [hx]; simp
    exact List.mem_cons_of_mem _ (List.mem_of_mem_filter this)

theorem filter_getLastD_dom {α : Type*} (R : α → α → Prop) (hR : ∀ x, R x x) (L : List α)
    (hL : L.Pairwise R) (p : α → Bool) (d : α) (b : α) (hb : b ∈ L) (hp : p b = true) :
    R b ((L.filter p).getLastD d) := by
  have hpw : (L.filter p).Pairwise R := hL.filter _
  have hbF : b ∈ L.filter p := List.mem_filter.2 ⟨hb, hp⟩
  rcases List.eq_nil_or_concat (L.filter p) with h | ⟨L', x, hx⟩
  all_goals try rw [List.concat_eq_append] at hx
  · rw [h] at hbF; simp at hbF
  · have e : (L' ++ [x]).getLastD d = x := by simp [List.getLastD_eq_getLast?]
    rw [hx, e]
    rw [hx] at hpw hbF
    rw [List.pairwise_append] at hpw
    rcases List.mem_append.1 hbF with h1 | h1
    · exact hpw.2.2 b h1 x (by simp)
    · simp at h1; subst h1; exact hR _

theorem stateAt_mem (I : Input X) (γ : ℝ) (tie : TieRule) (t : ℝ) :
    stateAt I γ tie t ∈ initialView :: finalHistory I γ tie := by
  unfold stateAt
  exact filter_getLastD_mem _ _ _

theorem stateAt_is_state (I : Input X) (γ : ℝ) (tie : TieRule) (t : ℝ) :
    ∃ i, stateAt I γ tie t = state I γ tie i := by
  rcases List.mem_cons.1 (stateAt_mem I γ tie t) with h | h
  · exact ⟨0, by rw [h, state_zero]⟩
  · obtain ⟨i, _, hi⟩ := hist_mem I γ tie _ _ h
    exact ⟨i, hi⟩

theorem stateAt_dom (I : Input X) (γ : ℝ) (hγ : 1 < γ) (tie : TieRule) (t : ℝ)
    (b : View) (hb : b ∈ finalHistory I γ tie) (hbt : b.clock ≤ t) :
    Rel b (stateAt I γ tie t) := by
  unfold stateAt
  exact filter_getLastD_dom Rel (fun x => ⟨le_refl _, List.prefix_refl _⟩) _
    (hist_pairwise I γ hγ tie _) _ _ b hb (decide_eq_true hbt)

theorem first_appearance (I : Input X) (γ : ℝ) (hγ : 1 < γ) (tie : TieRule) :
    ∀ n, ∀ ev ∈ (state I γ tie n).output, ∃ j ≤ n, ev ∈ (state I γ tie j).output ∧
      (state I γ tie j).clock = ev.time
  | 0, ev, hev => by rw [state_zero] at hev; simp [initialView] at hev
  | n + 1, ev, hev => by
    rcases Proof.step_cases I γ hγ tie n with ⟨_, ho⟩ | ⟨r, s, P, _, _, _, ho, _⟩
    · rw [ho] at hev
      obtain ⟨j, hj, h⟩ := first_appearance I γ hγ tie n ev hev
      exact ⟨j, by omega, h⟩
    · rw [ho, List.mem_append] at hev
      rcases hev with hev | hev
      · obtain ⟨j, hj, h⟩ := first_appearance I γ hγ tie n ev hev
        exact ⟨j, by omega, h⟩
      · simp at hev; subst hev
        exact ⟨n + 1, le_refl _, by rw [ho]; simp, rfl⟩

theorem output_eq_state (I : Input X) (γ : ℝ) (tie : TieRule) :
    output I γ tie = (state I γ tie (stopIndex I γ tie)).output := rfl

end OFFci

namespace OFFci

variable {X : Type*} [MetricSpace X]

theorem free_iff (I : Input X) (γ : ℝ) (hγ : 1 < γ) (tie : TieRule) (t : ℝ) (ht : 0 ≤ t)
    (r : ℕ) : r ∈ freeAt I γ tie t ↔ ∃ ev ∈ output I γ tie, ev.request = r ∧
      I.arrival (.inl r) ≤ t ∧ t < ev.time := by
  constructor
  · intro hr
    have hr' := hr
    unfold freeAt at hr'
    rw [Finset.mem_filter] at hr'
    obtain ⟨hrR, hat, hns⟩ := hr'
    have hEC := Proof.exec_correct I γ hγ tie
    have hperf := hEC.2.1.1
    have hmem : r ∈ (eventEdges (output I γ tie)).image Prod.fst := by rw [hperf.2.1]; exact hrR
    obtain ⟨e, he, hfst⟩ := Finset.mem_image.1 hmem
    unfold eventEdges at he
    rw [List.mem_toFinset, List.mem_map] at he
    obtain ⟨ev, hev, rfl⟩ := he
    refine ⟨ev, hev, hfst, hat, ?_⟩
    by_contra hle
    push Not at hle
    rw [output_eq_state] at hev
    obtain ⟨j, hj, hevj, hclk⟩ := first_appearance I γ hγ tie _ ev hev
    have hdom := stateAt_dom I γ hγ tie t (state I γ tie j) (state_mem_hist I γ tie hj)
      (by rw [hclk]; exact hle)
    have hev' : ev ∈ (stateAt I γ tie t).output := hdom.2.subset hevj
    obtain ⟨i, hi⟩ := stateAt_is_state I γ tie t
    have hsv := (Proof.engine_inv I γ hγ tie i).1
    apply hns
    rw [hi] at hev' ⊢
    rw [hsv.2.2.2.2.2.2.2.1]
    show r ∈ (eventEdges _).image Prod.fst
    rw [Finset.mem_image]
    refine ⟨(ev.request, ev.server), ?_, hfst⟩
    unfold eventEdges
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨ev, hev', rfl⟩
  · rintro ⟨ev, hev, rfl, hat, hlt⟩
    exact (Proof.stable_facts I γ hγ tie t ht).2.2.2.2.2 ev hev hat hlt

theorem output_nodup (I : Input X) (γ : ℝ) (hγ : 1 < γ) (tie : TieRule) :
    (output I γ tie).Nodup :=
  List.Nodup.of_map _ (Proof.exec_correct I γ hγ tie).2.1.2.1

theorem card_free (I : Input X) (γ : ℝ) (hγ : 1 < γ) (tie : TieRule) (t : ℝ) (ht : 0 ≤ t) :
    ((output I γ tie).toFinset.filter
      (fun ev => I.arrival (.inl ev.request) ≤ t ∧ t < ev.time)).card =
      (freeAt I γ tie t).card := by
  have hnd := (Proof.exec_correct I γ hγ tie).2.1.2.1
  apply Finset.card_bij (fun ev _ => ev.request)
  · intro ev hev
    rw [Finset.mem_filter, List.mem_toFinset] at hev
    exact (free_iff I γ hγ tie t ht _).2 ⟨ev, hev.1, rfl, hev.2.1, hev.2.2⟩
  · intro a ha b hb hab
    rw [Finset.mem_filter, List.mem_toFinset] at ha hb
    exact List.inj_on_of_nodup_map hnd ha.1 hb.1 hab
  · intro r hr
    obtain ⟨ev, hev, rfl, hat, hlt⟩ := (free_iff I γ hγ tie t ht r).1 hr
    exact ⟨ev, by rw [Finset.mem_filter, List.mem_toFinset]; exact ⟨hev, hat, hlt⟩, rfl⟩

theorem waiting_eq (I : Input X) (γ : ℝ) (hγ : 1 < γ) (tie : TieRule) :
    ENNReal.ofReal (requestWaiting I γ tie) =
      ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal ((freeAt I γ tie t).card : ℝ) := by
  have hEC := Proof.exec_correct I γ hγ tie
  have hnd := output_nodup I γ hγ tie
  have hfeas := hEC.2.1
  set E := (output I γ tie).toFinset with hE
  have hreqI : ∀ ev ∈ E, Sum.inl ev.request ∈ I.items := by
    intro ev hev
    rw [hE, List.mem_toFinset] at hev
    have : ev.request ∈ I.requests := by
      rw [← hfeas.1.2.1, Finset.mem_image]
      exact ⟨(ev.request, ev.server), by unfold eventEdges; rw [List.mem_toFinset, List.mem_map]; exact ⟨ev, hev, rfl⟩, rfl⟩
    unfold Input.items; simp [this]
  have hge : ∀ ev ∈ E, I.arrival (.inl ev.request) ≤ ev.time := by
    intro ev hev
    rw [hE, List.mem_toFinset] at hev
    exact le_trans (le_max_left _ _) (hfeas.2.2.2 ev hev)
  have h0 : ∀ ev ∈ E, 0 ≤ I.arrival (.inl ev.request) := fun ev hev =>
    I.arrival_nonneg _ (hreqI ev hev)
  have hW : requestWaiting I γ tie = ∑ ev ∈ E, (ev.time - I.arrival (.inl ev.request)) := by
    unfold requestWaiting
    rw [hE, List.sum_toFinset _ hnd]
  rw [hW, ENNReal.ofReal_sum_of_nonneg (fun ev hev => sub_nonneg.2 (hge ev hev))]
  have hind : ∀ ev ∈ E, ENNReal.ofReal (ev.time - I.arrival (.inl ev.request)) =
      ∫⁻ t in Set.Ici (0 : ℝ), (Set.Ico (I.arrival (.inl ev.request)) ev.time).indicator 1 t := by
    intro ev hev
    rw [lintegral_indicator_one measurableSet_Ico, Measure.restrict_apply measurableSet_Ico]
    have : Set.Ico (I.arrival (.inl ev.request)) ev.time ∩ Set.Ici 0 =
        Set.Ico (I.arrival (.inl ev.request)) ev.time := by
      apply Set.inter_eq_left.2
      intro x hx; exact le_trans (h0 ev hev) hx.1
    rw [this, Real.volume_Ico]
  rw [Finset.sum_congr rfl hind, ← lintegral_finset_sum]
  · apply setLIntegral_congr_fun measurableSet_Ici
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := ht
    show ∑ b ∈ E, (Set.Ico (I.arrival (Sum.inl b.request)) b.time).indicator 1 t =
      ENNReal.ofReal ((freeAt I γ tie t).card : ℝ)
    rw [← card_free I γ hγ tie t ht0, ENNReal.ofReal_natCast]
    simp only [Set.indicator_apply, Set.mem_Ico, Pi.one_apply]
    rw [Finset.sum_boole]
  · intro ev _
    exact measurable_const.indicator measurableSet_Ico

end OFFci

namespace OFFci

variable {X : Type*} [MetricSpace X]

noncomputable def termArr (I : Input X) (Mstar : Matching) (b : View) (r : ℕ) : ℝ :=
  match terminal (optimalWalk b.off Mstar (I.size + 1) r) with
  | some s => I.arrival (.inr s)
  | none => 0

noncomputable def CC (I : Input X) (γ : ℝ) (tie : TieRule) (Mstar : Matching) : Finset ℝ :=
  {0} ∪ I.items.image I.arrival ∪ ((output I γ tie).map MatchEvent.time).toFinset ∪
    ((finalHistory I γ tie).map View.clock).toFinset ∪
    ((initialView :: finalHistory I γ tie).flatMap
      (fun b => I.requests.toList.map (termArr I Mstar b))).toFinset

section
variable (I : Input X) (γ : ℝ) (tie : TieRule) (Mstar : Matching)

theorem cc0 : (0 : ℝ) ∈ CC I γ tie Mstar := by simp [CC]
theorem ccArr (v : Vertex) (hv : v ∈ I.items) : I.arrival v ∈ CC I γ tie Mstar := by
  unfold CC; simp only [Finset.mem_union, Finset.mem_image]; left; left; left; right; exact ⟨v, hv, rfl⟩
theorem ccOut (ev : MatchEvent) (h : ev ∈ output I γ tie) : ev.time ∈ CC I γ tie Mstar := by
  unfold CC; simp only [Finset.mem_union, List.mem_toFinset, List.mem_map]
  left; left; right; exact ⟨ev, h, rfl⟩
theorem ccClk (b : View) (h : b ∈ finalHistory I γ tie) : b.clock ∈ CC I γ tie Mstar := by
  unfold CC; simp only [Finset.mem_union, List.mem_toFinset, List.mem_map]
  left; right; exact ⟨b, h, rfl⟩
theorem ccTerm (b : View) (hb : b ∈ initialView :: finalHistory I γ tie) (r : ℕ)
    (hr : r ∈ I.requests) : termArr I Mstar b r ∈ CC I γ tie Mstar := by
  unfold CC; simp only [Finset.mem_union, List.mem_toFinset, List.mem_flatMap, List.mem_map]
  right; exact ⟨b, hb, r, Finset.mem_toList.2 hr, rfl⟩
end

def Prof (C : Finset ℝ) (t t' : ℝ) : Prop := ∀ c ∈ C, (c ≤ t ↔ c ≤ t') ∧ (c = t ↔ c = t')

section
variable (I : Input X) (γ : ℝ) (tie : TieRule) (Mstar : Matching)

theorem inv_stateAt (t t' : ℝ) (hP : Prof (CC I γ tie Mstar) t t') :
    stateAt I γ tie t = stateAt I γ tie t' := by
  unfold stateAt
  congr 1
  apply List.filter_congr
  intro b hb
  exact decide_eq_decide.2 (hP _ (ccClk I γ tie Mstar b hb)).1

theorem inv_stable (t t' : ℝ) (hP : Prof (CC I γ tie Mstar) t t') :
    stable I γ tie t ↔ stable I γ tie t' := by
  unfold stable
  have h0 := hP 0 (cc0 I γ tie Mstar)
  have hA : ∀ v ∈ I.items, (I.arrival v ≠ t ↔ I.arrival v ≠ t') := fun v hv =>
    not_congr (hP _ (ccArr I γ tie Mstar v hv)).2
  have hO : ∀ e ∈ output I γ tie, (e.time ≠ t ↔ e.time ≠ t') := fun e he =>
    not_congr (hP _ (ccOut I γ tie Mstar e he)).2
  constructor
  · rintro ⟨a, b, c⟩
    exact ⟨h0.1.1 a, fun v hv => (hA v hv).1 (b v hv), fun e he => (hO e he).1 (c e he)⟩
  · rintro ⟨a, b, c⟩
    exact ⟨h0.1.2 a, fun v hv => (hA v hv).2 (b v hv), fun e he => (hO e he).2 (c e he)⟩

theorem req_items (r : ℕ) (hr : r ∈ I.requests) : (Sum.inl r : Vertex) ∈ I.items := by
  unfold Input.items; simp [hr]

theorem inv_freeAt (t t' : ℝ) (hP : Prof (CC I γ tie Mstar) t t') :
    freeAt I γ tie t = freeAt I γ tie t' := by
  unfold freeAt
  rw [inv_stateAt I γ tie Mstar t t' hP]
  apply Finset.filter_congr
  intro r hr
  rw [(hP _ (ccArr I γ tie Mstar _ (req_items I r hr))).1]

theorem inv_path (t t' : ℝ) (hP : Prof (CC I γ tie Mstar) t t') (r : ℕ) :
    optimalPath I γ tie Mstar t r = optimalPath I γ tie Mstar t' r := by
  unfold optimalPath; rw [inv_stateAt I γ tie Mstar t t' hP]

theorem inv_part (t t' : ℝ) (hP : Prof (CC I γ tie Mstar) t t') (r : ℕ) :
    optimalPart I γ tie Mstar t r = optimalPart I γ tie Mstar t' r := by
  unfold optimalPart; rw [inv_path I γ tie Mstar t t' hP]

theorem inv_len (t t' : ℝ) (hP : Prof (CC I γ tie Mstar) t t') (r : ℕ) :
    optimalLength I γ tie Mstar t r = optimalLength I γ tie Mstar t' r := by
  unfold optimalLength; rw [inv_part I γ tie Mstar t t' hP]

theorem term_arr_mem (t : ℝ) (r : ℕ) (hr : r ∈ I.requests) (s : ℕ)
    (hs : terminal (optimalPath I γ tie Mstar t r) = some s) :
    I.arrival (.inr s) ∈ CC I γ tie Mstar := by
  have := ccTerm I γ tie Mstar _ (stateAt_mem I γ tie t) r hr
  have e : termArr I Mstar (stateAt I γ tie t) r = I.arrival (.inr s) := by
    unfold termArr
    have hs' : terminal (optimalWalk (stateAt I γ tie t).off Mstar (I.size + 1) r) = some s := hs
    rw [hs']
  rwa [e] at this

theorem inv_caseOne (t t' : ℝ) (hP : Prof (CC I γ tie Mstar) t t') (r : ℕ)
    (hr : r ∈ I.requests) :
    CaseOne I γ tie Mstar t r ↔ CaseOne I γ tie Mstar t' r := by
  unfold CaseOne
  rw [← inv_path I γ tie Mstar t t' hP]
  constructor
  · rintro ⟨s, hs, hlt⟩
    have h := (hP _ (term_arr_mem I γ tie Mstar t r hr s hs)).1
    exact ⟨s, hs, lt_of_not_ge (fun h' => (not_le.2 hlt) (h.2 h'))⟩
  · rintro ⟨s, hs, hlt⟩
    have h := (hP _ (term_arr_mem I γ tie Mstar t r hr s hs)).1
    exact ⟨s, hs, lt_of_not_ge (fun h' => (not_le.2 hlt) (h.1 h'))⟩

theorem inv_caseTwo (t t' : ℝ) (hP : Prof (CC I γ tie Mstar) t t') (r : ℕ)
    (hr : r ∈ I.requests) :
    CaseTwo I γ tie Mstar t r ↔ CaseTwo I γ tie Mstar t' r := by
  unfold CaseTwo
  rw [← inv_path I γ tie Mstar t t' hP]
  constructor
  · rintro ⟨s, hs, hle⟩
    exact ⟨s, hs, (hP _ (term_arr_mem I γ tie Mstar t r hr s hs)).1.1 hle⟩
  · rintro ⟨s, hs, hle⟩
    exact ⟨s, hs, (hP _ (term_arr_mem I γ tie Mstar t r hr s hs)).1.2 hle⟩

theorem freeAt_sub (t : ℝ) : freeAt I γ tie t ⊆ I.requests := by
  unfold freeAt; exact Finset.filter_subset _ _

theorem inv_caseOneEdgeRate (t t' : ℝ) (hP : Prof (CC I γ tie Mstar) t t') (e : Edge) :
    caseOneEdgeRate I γ tie Mstar e t = caseOneEdgeRate I γ tie Mstar e t' := by
  unfold caseOneEdgeRate
  by_cases hs : stable I γ tie t
  · have hs' := (inv_stable I γ tie Mstar t t' hP).1 hs
    rw [if_pos hs, if_pos hs', inv_freeAt I γ tie Mstar t t' hP]
    apply Finset.sum_congr rfl
    intro r hr
    have hrR := freeAt_sub I γ tie t' hr
    rw [inv_path I γ tie Mstar t t' hP r]
    by_cases hc : CaseOne I γ tie Mstar t r
    · have hc' := (inv_caseOne I γ tie Mstar t t' hP r hrR).1 hc
      simp only [hc, hc', true_and]
    · have hc' : ¬ CaseOne I γ tie Mstar t' r := fun h => hc ((inv_caseOne I γ tie Mstar t t' hP r hrR).2 h)
      simp only [hc, hc', false_and, if_false]
  · have hs' : ¬ stable I γ tie t' := fun h => hs ((inv_stable I γ tie Mstar t t' hP).2 h)
    rw [if_neg hs, if_neg hs']

theorem inv_chargeRate (t t' : ℝ) (hP : Prof (CC I γ tie Mstar) t t') (e : Edge) :
    chargeRate I γ tie Mstar e t = chargeRate I γ tie Mstar e t' := by
  unfold chargeRate
  by_cases hs : stable I γ tie t
  · have hs' := (inv_stable I γ tie Mstar t t' hP).1 hs
    rw [if_pos hs, if_pos hs', inv_freeAt I γ tie Mstar t t' hP]
    apply Finset.sum_congr rfl
    intro r hr
    have hrR := freeAt_sub I γ tie t' hr
    rw [inv_part I γ tie Mstar t t' hP r, inv_len I γ tie Mstar t t' hP r]
    by_cases hc : CaseTwo I γ tie Mstar t r
    · have hc' := (inv_caseTwo I γ tie Mstar t t' hP r hrR).1 hc
      simp only [hc, hc', true_and]
    · have hc' : ¬ CaseTwo I γ tie Mstar t' r := fun h => hc ((inv_caseTwo I γ tie Mstar t t' hP r hrR).2 h)
      simp only [hc, hc', false_and, if_false]
  · have hs' : ¬ stable I γ tie t' := fun h => hs ((inv_stable I γ tie Mstar t t' hP).2 h)
    rw [if_neg hs, if_neg hs']

end

end OFFci

namespace OFFci

variable {X : Type*} [MetricSpace X]

theorem sum_unit_bound (s : Finset ℕ) (g : ℕ → ℝ) (h : ∀ r ∈ s, 0 ≤ g r ∧ g r ≤ 1) :
    0 ≤ ∑ r ∈ s, g r ∧ ∑ r ∈ s, g r ≤ s.card := by
  refine ⟨Finset.sum_nonneg (fun r hr => (h r hr).1), ?_⟩
  calc ∑ r ∈ s, g r ≤ ∑ r ∈ s, (1 : ℝ) := Finset.sum_le_sum (fun r hr => (h r hr).2)
    _ = s.card := by simp

section
variable (I : Input X) (γ : ℝ) (tie : TieRule) (Mstar : Matching)

theorem card_free_le (t : ℝ) : (freeAt I γ tie t).card ≤ I.requests.card :=
  Finset.card_le_card (freeAt_sub I γ tie t)

theorem edge_nonneg' (e : Edge) : 0 ≤ edgeDistance I e := by
  unfold edgeDistance taDistance; positivity

theorem c1edge_bound (e : Edge) (t : ℝ) :
    0 ≤ caseOneEdgeRate I γ tie Mstar e t ∧
      caseOneEdgeRate I γ tie Mstar e t ≤ I.requests.card := by
  unfold caseOneEdgeRate
  split_ifs
  · have := sum_unit_bound (freeAt I γ tie t)
      (fun r => if CaseOne I γ tie Mstar t r ∧ lastEdge (optimalPath I γ tie Mstar t r) = some e
        then (1 : ℝ) else 0) (fun r _ => by split_ifs <;> norm_num)
    exact ⟨this.1, this.2.trans (by exact_mod_cast card_free_le I γ tie t)⟩
  · exact ⟨le_refl _, by positivity⟩

theorem charge_bound (e : Edge) (t : ℝ) :
    0 ≤ chargeRate I γ tie Mstar e t ∧ chargeRate I γ tie Mstar e t ≤ I.requests.card := by
  unfold chargeRate
  split_ifs
  · have := sum_unit_bound (freeAt I γ tie t)
      (fun r => if CaseTwo I γ tie Mstar t r ∧ e ∈ optimalPart I γ tie Mstar t r then
        edgeDistance I e / optimalLength I γ tie Mstar t r else 0) (fun r _ => by
      split_ifs with h
      · have hlen : 0 ≤ optimalLength I γ tie Mstar t r :=
          Finset.sum_nonneg (s := optimalPart I γ tie Mstar t r) (fun e _ => edge_nonneg' I e)
        refine ⟨div_nonneg (edge_nonneg' I e) hlen, div_le_one_of_le₀ ?_ hlen⟩
        exact Finset.single_le_sum (f := edgeDistance I) (fun e _ => edge_nonneg' I e) h.2
      · norm_num)
    exact ⟨this.1, this.2.trans (by exact_mod_cast card_free_le I γ tie t)⟩
  · exact ⟨le_refl _, by positivity⟩

theorem c1_bound (t : ℝ) :
    0 ≤ caseOneRate I γ tie Mstar t ∧
      caseOneRate I γ tie Mstar t ≤ Mstar.card * I.requests.card := by
  unfold caseOneRate
  refine ⟨Finset.sum_nonneg (fun e _ => (c1edge_bound I γ tie Mstar e t).1), ?_⟩
  calc ∑ e ∈ Mstar, caseOneEdgeRate I γ tie Mstar e t ≤ ∑ e ∈ Mstar, (I.requests.card : ℝ) :=
        Finset.sum_le_sum (fun e _ => (c1edge_bound I γ tie Mstar e t).2)
    _ = Mstar.card * I.requests.card := by simp

theorem free_empty_late (hγ : 1 < γ) (t : ℝ) (ht : (CC I γ tie Mstar).max' ⟨0, cc0 I γ tie Mstar⟩ < t) :
    freeAt I γ tie t = ∅ := by
  have hT0 : 0 ≤ (CC I γ tie Mstar).max' ⟨0, cc0 I γ tie Mstar⟩ :=
    Finset.le_max' _ _ (cc0 I γ tie Mstar)
  apply Finset.eq_empty_of_forall_notMem
  intro r hr
  obtain ⟨ev, hev, _, _, hlt⟩ := (free_iff I γ hγ tie t (by linarith) r).1 hr
  have := Finset.le_max' _ _ (ccOut I γ tie Mstar ev hev)
  linarith

theorem pointwise_eq (hγ : 1 < γ) (hMstar : IsOptimal I Mstar) (t : ℝ) (hs : stable I γ tie t) :
    ((freeAt I γ tie t).card : ℝ) =
      caseOneRate I γ tie Mstar t + ∑ e ∈ Mstar, chargeRate I γ tie Mstar e t := by
  unfold caseOneRate caseOneEdgeRate chargeRate
  simp only [hs, if_true]
  rw [Finset.sum_comm, Finset.sum_comm (s := Mstar), ← Finset.sum_add_distrib,
    Finset.card_eq_sum_ones, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hr' := hr
  unfold freeAt at hr'
  rw [Finset.mem_filter] at hr'
  obtain ⟨hrR, hat, hns⟩ := hr'
  have hSF := Proof.stable_facts I γ hγ tie t hs.1
  have hW := Proof.walk_facts I.requests I.servers (stateAt I γ tie t).off Mstar hSF.2.2.1
    hMstar.1.1 hMstar.1.2.1 hMstar.1.2.2 r hrR hns
  obtain ⟨_, _, _, ⟨s, _, hterm, _, _, _, p, hlast, hpsM, _⟩, _⟩ := hW
  have hterm' : terminal (optimalPath I γ tie Mstar t r) = some s := hterm
  have hlast' : lastEdge (optimalPath I γ tie Mstar t r) = some (p, s) := hlast
  by_cases hcase : I.arrival (.inr s) ≤ t
  · have hC2 : CaseTwo I γ tie Mstar t r := ⟨s, hterm', hcase⟩
    have hC1 : ¬ CaseOne I γ tie Mstar t r := by
      rintro ⟨s', hs', hlt⟩
      rw [hterm'] at hs'
      cases hs'
      linarith
    have hage := (lemma_4_4 I γ hγ tie Mstar hMstar t hs r hr hC2).1
    have hpos : 0 < age I (.inl r) t := by
      unfold age
      have hne := hs.2.1 _ (req_items I r hrR)
      exact sub_pos.2 (lt_of_le_of_ne hat hne)
    have hlen : optimalLength I γ tie Mstar t r ≠ 0 := by linarith
    simp only [hC1, hC2, false_and, if_false, true_and, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_ite_mem]
    have hsub : Mstar ∩ optimalPart I γ tie Mstar t r = optimalPart I γ tie Mstar t r :=
      Finset.inter_eq_right.2 Finset.inter_subset_right
    rw [hsub, ← Finset.sum_div]
    rw [Nat.cast_one]
    exact (div_self hlen).symm
  · push Not at hcase
    have hC1 : CaseOne I γ tie Mstar t r := ⟨s, hterm', hcase⟩
    have hC2 : ¬ CaseTwo I γ tie Mstar t r := by
      rintro ⟨s', hs', hle⟩
      rw [hterm'] at hs'
      cases hs'
      linarith
    simp only [hC1, hC2, false_and, if_false, true_and, Finset.sum_const_zero, add_zero, hlast',
      Option.some.injEq]
    rw [Finset.sum_ite_eq, if_pos hpsM, Nat.cast_one]

end

end OFFci

open OFFci in
theorem solution {X : Type*} [MetricSpace X] (I : Input X)
    (γ : ℝ) (hγ : 1 < γ) (tie : TieRule) (Mstar : Matching)
    (hMstar : IsOptimal I Mstar) :
    IntegrableOn (caseOneRate I γ tie Mstar) (Set.Ici (0 : ℝ)) ∧
    (∀ e ∈ Mstar, IntegrableOn (chargeRate I γ tie Mstar e) (Set.Ici (0 : ℝ))) ∧
    IntegrableOn (fun t => ((freeAt I γ tie t).card : ℝ)) (Set.Ici (0 : ℝ)) ∧
    (∀ t, 0 ≤ caseOneRate I γ tie Mstar t) ∧
    (∀ e ∈ Mstar, ∀ t, 0 ≤ chargeRate I γ tie Mstar e t) ∧
    ENNReal.ofReal (requestWaiting I γ tie) =
      ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal ((freeAt I γ tie t).card : ℝ) ∧
    ENNReal.ofReal (requestWaiting I γ tie) =
      Wone I γ tie Mstar + ∑ e ∈ Mstar, edgeCharge I γ tie Mstar e := by
  set C := CC I γ tie Mstar
  set T := C.max' ⟨0, cc0 I γ tie Mstar⟩
  have hlate := free_empty_late I γ tie Mstar hγ
  have hm1 : Measurable (caseOneRate I γ tie Mstar) := by
    apply measurable_of_profile C
    intro t t' hP
    unfold caseOneRate
    exact Finset.sum_congr rfl (fun e _ => inv_caseOneEdgeRate I γ tie Mstar t t' hP e)
  have hm2 : ∀ e, Measurable (chargeRate I γ tie Mstar e) := fun e => by
    apply measurable_of_profile C
    intro t t' hP
    exact inv_chargeRate I γ tie Mstar t t' hP e
  have hm3 : Measurable (fun t => ((freeAt I γ tie t).card : ℝ)) := by
    apply measurable_of_profile C
    intro t t' hP
    simp only [inv_freeAt I γ tie Mstar t t' hP]
  have hW := waiting_eq I γ hγ tie
  refine ⟨?_, ?_, ?_, fun t => (c1_bound I γ tie Mstar t).1,
    fun e _ t => (charge_bound I γ tie Mstar e t).1, hW, ?_⟩
  · apply integrableOn_of_profile C _ (Mstar.card * I.requests.card) T
    · intro t t' hP
      unfold caseOneRate
      exact Finset.sum_congr rfl (fun e _ => inv_caseOneEdgeRate I γ tie Mstar t t' hP e)
    · intro t
      rw [abs_of_nonneg (c1_bound I γ tie Mstar t).1]; exact (c1_bound I γ tie Mstar t).2
    · intro t ht
      unfold caseOneRate caseOneEdgeRate
      simp [hlate t ht]
  · intro e _
    apply integrableOn_of_profile C _ (I.requests.card) T
    · intro t t' hP; exact inv_chargeRate I γ tie Mstar t t' hP e
    · intro t
      rw [abs_of_nonneg (charge_bound I γ tie Mstar e t).1]; exact (charge_bound I γ tie Mstar e t).2
    · intro t ht
      unfold chargeRate
      simp [hlate t ht]
  · apply integrableOn_of_profile C _ (I.requests.card) T
    · intro t t' hP; simp only [inv_freeAt I γ tie Mstar t t' hP]
    · intro t
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast card_free_le I γ tie t
    · intro t ht
      simp [hlate t ht]
  · rw [hW]
    unfold Wone edgeCharge
    rw [← lintegral_finsetSum _ (fun e _ => (hm2 e).ennreal_ofReal),
      ← lintegral_add_left hm1.ennreal_ofReal]
    apply setLIntegral_congr_fun_ae measurableSet_Ici
    let S : Finset ℝ := I.items.image I.arrival ∪ ((output I γ tie).map MatchEvent.time).toFinset
    have hS : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ (S : Set ℝ) :=
      measure_eq_zero_iff_ae_notMem.1 (S.finite_toSet.measure_zero _)
    filter_upwards [hS] with t htS ht0
    have hst : stable I γ tie t := by
      refine ⟨ht0, fun v hv h => htS ?_, fun e he h => htS ?_⟩
      · simp only [S, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image]
        left; exact ⟨v, hv, h⟩
      · simp only [S, Finset.coe_union, Set.mem_union, Finset.mem_coe, List.mem_toFinset,
          List.mem_map]
        right; exact ⟨e, he, h⟩
    rw [pointwise_eq I γ tie Mstar hγ hMstar t hst,
      ENNReal.ofReal_add (c1_bound I γ tie Mstar t).1
        (Finset.sum_nonneg (fun e _ => (charge_bound I γ tie Mstar e t).1)),
      ENNReal.ofReal_sum_of_nonneg (fun e _ => (charge_bound I γ tie Mstar e t).1)]

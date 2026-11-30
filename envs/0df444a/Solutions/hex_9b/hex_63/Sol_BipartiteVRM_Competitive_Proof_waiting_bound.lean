-- Prove2me | solution 1 for BipartiteVRM.Competitive.Proof.waiting_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:07:22.628924+00:00
-- url     : https://prove2.me/submissions/236bd355-738a-433f-99b6-b63453867fec

import Theorems.hex_d2.hex_7a.Thm_BipartiteVRM_Competitive_Proof_pointwise
import Theorems.hex_44.hex_dc.Thm_BipartiteVRM_Competitive_Proof_charge_integral
import Theorems.hex_66.hex_b7.Thm_BipartiteVRM_Competitive_Proof_stable_facts
import Theorems.hex_b7.hex_31.Thm_BipartiteVRM_Competitive_Proof_exec_correct
import Theorems.hex_79.hex_fe.Thm_BipartiteVRM_Competitive_offline_attainment
import Theorems.hex_e7.hex_fd.Thm_BipartiteVRM_Competitive_lemma_2_1

set_option autoImplicit false

open Classical MeasureTheory
open BipartiteVRM.Competitive

noncomputable def WB_h1 {X : Type*} (I : Input X) (e : Edge) (t : ℝ) : ℝ :=
  if I.arrival (.inl e.1) ≤ t ∧ t < I.arrival (.inr e.2) then (1 : ℝ) else 0

noncomputable def WB_g {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (e : Edge) (t : ℝ) : ℝ :=
  if I.arrival (.inl e.1) < t ∧ t ≤ I.arrival (.inl e.1) + (γ + 1) * OPT I then
    min 1 ((γ + 1) * edgeDistance I e / (t - I.arrival (.inl e.1))) else 0

theorem WB_ofReal_list_sum (L : List MatchEvent) (f : MatchEvent → ℝ) (hf : ∀ ev ∈ L, 0 ≤ f ev) :
    ENNReal.ofReal ((L.map f).sum) = (L.map (fun ev => ENNReal.ofReal (f ev))).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ENNReal.ofReal_add (hf x (by simp)) (List.sum_nonneg (by
      intro y hy; obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy; exact hf z (by simp [hz])))]
    rw [ih (fun ev hev => hf ev (by simp [hev]))]

theorem WB_lintegral_list_sum (L : List MatchEvent) (F : MatchEvent → ℝ → ENNReal)
    (hF : ∀ ev, Measurable (F ev)) :
    ∫⁻ t, (L.map (fun ev => F ev t)).sum = (L.map (fun ev => ∫⁻ t, F ev t)).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [lintegral_add_left (hF x), ih]

theorem WB_indicator_sum (L : List MatchEvent) (a b : MatchEvent → ℝ) (t : ℝ) :
    (L.map (fun ev => (Set.Ico (a ev) (b ev)).indicator (1 : ℝ → ENNReal) t)).sum =
      ((L.filter (fun ev => decide (a ev ≤ t ∧ t < b ev))).length : ENNReal) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    by_cases h : a x ≤ t ∧ t < b x
    · rw [List.filter_cons_of_pos (by simpa using h)]
      simp only [Set.indicator_apply, Set.mem_Ico, h, and_self, if_true, Pi.one_apply,
        List.length_cons, Nat.cast_add, Nat.cast_one]
      ring
    · rw [List.filter_cons_of_neg (by simpa using h)]
      simp [Set.mem_Ico, h]

theorem WB_h1_meas {X : Type*} (I : Input X) (e : Edge) : Measurable (WB_h1 I e) := by
  unfold WB_h1
  exact Measurable.ite ((measurableSet_le measurable_const measurable_id).inter
    (measurableSet_lt measurable_id measurable_const)) measurable_const measurable_const

theorem WB_g_meas {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (e : Edge) :
    Measurable (WB_g I γ e) := by
  unfold WB_g
  exact Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_le measurable_id measurable_const))
    (measurable_const.min (measurable_const.div (measurable_id.sub measurable_const)))
    measurable_const

theorem WB_edgeDistance_nonneg {X : Type*} [MetricSpace X] (I : Input X) (e : Edge) :
    0 ≤ edgeDistance I e := by
  unfold edgeDistance taDistance; positivity

theorem WB_h1_nonneg {X : Type*} (I : Input X) (e : Edge) (t : ℝ) : 0 ≤ WB_h1 I e t := by
  unfold WB_h1; split_ifs <;> norm_num

theorem WB_g_nonneg {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (hγ : 1 < γ)
    (e : Edge) (t : ℝ) : 0 ≤ WB_g I γ e t := by
  unfold WB_g
  split_ifs with h
  · refine le_min zero_le_one (div_nonneg ?_ (sub_pos.2 h.1).le)
    have := WB_edgeDistance_nonneg I e
    have : 0 ≤ γ + 1 := by linarith
    positivity
  · exact le_rfl

theorem WB_h1_lintegral {X : Type*} [MetricSpace X] (I : Input X) (e : Edge) :
    ∫⁻ t, ENNReal.ofReal (WB_h1 I e t) ≤ ENNReal.ofReal (edgeDistance I e) := by
  have hfun : (fun t => ENNReal.ofReal (WB_h1 I e t)) =
      (Set.Ico (I.arrival (.inl e.1)) (I.arrival (.inr e.2))).indicator (1 : ℝ → ENNReal) := by
    funext t
    unfold WB_h1
    by_cases h : I.arrival (.inl e.1) ≤ t ∧ t < I.arrival (.inr e.2)
    · simp [h, Set.mem_Ico]
    · simp [h, Set.mem_Ico]
  rw [hfun, lintegral_indicator_one measurableSet_Ico, Real.volume_Ico]
  apply ENNReal.ofReal_le_ofReal
  unfold edgeDistance taDistance
  have := neg_abs_le (I.arrival (Sum.inl e.1) - I.arrival (Sum.inr e.2))
  have := dist_nonneg (x := I.location (Sum.inl e.1)) (y := I.location (Sum.inr e.2))
  linarith

theorem solution {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (hγ : 1 < γ)
    (tie : TieRule) (hm : 0 < I.size) :
    requestWaiting I γ tie ≤ (1 + (γ + 1) * (1 + Real.log (I.size : ℝ))) * OPT I := by
  obtain ⟨hatt, Mstar, hMstar⟩ := offline_attainment I
  have hOPT : OPT I = matchingDistance I Mstar := lemma_2_1 I Mstar hMstar
  have hOPT0 : 0 ≤ OPT I := hatt.2.1
  have hfeas : FeasibleOutput I (output I γ tie) := (Proof.exec_correct I γ hγ tie).2.1
  have hcard : Mstar.card = I.size := by
    show Mstar.card = I.requests.card
    rw [← hMstar.1.2.1]
    exact (Finset.card_image_of_injOn (fun x hx y hy hxy => hMstar.1.1.2.1 x hx y hy hxy)).symm
  have hmR : (0 : ℝ) < (I.size : ℝ) := by exact_mod_cast hm
  have hlog : 0 ≤ Real.log (I.size : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  have hreqmem : ∀ ev ∈ output I γ tie, ev.request ∈ I.requests := by
    intro ev hev
    rw [← hfeas.1.2.1]
    exact Finset.mem_image.2 ⟨(ev.request, ev.server),
      List.mem_toFinset.2 (List.mem_map.2 ⟨ev, hev, rfl⟩), rfl⟩
  have hareq : ∀ ev ∈ output I γ tie, 0 ≤ I.arrival (.inl ev.request) := fun ev hev =>
    I.arrival_nonneg _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hreqmem ev hev)))
  have htime : ∀ ev ∈ output I γ tie, I.arrival (.inl ev.request) ≤ ev.time := fun ev hev =>
    le_trans (le_max_left _ _) (hfeas.2.2.2 ev hev)
  -- Step 1: W_R as an integral of the count
  have h1 : ENNReal.ofReal (requestWaiting I γ tie) =
      ∫⁻ t, (((output I γ tie).filter (fun ev =>
        decide (I.arrival (.inl ev.request) ≤ t ∧ t < ev.time))).length : ENNReal) := by
    unfold requestWaiting
    rw [WB_ofReal_list_sum _ _ (fun ev hev => sub_nonneg.2 (htime ev hev))]
    have : ((output I γ tie).map (fun ev => ENNReal.ofReal (ev.time - I.arrival (.inl ev.request)))) =
        (output I γ tie).map (fun ev => ∫⁻ t,
          (Set.Ico (I.arrival (.inl ev.request)) ev.time).indicator (1 : ℝ → ENNReal) t) := by
      apply List.map_congr_left
      intro ev _
      rw [lintegral_indicator_one measurableSet_Ico, Real.volume_Ico]
    rw [this, ← WB_lintegral_list_sum _ _ (fun ev => measurable_one.indicator measurableSet_Ico)]
    congr 1
    funext t
    exact WB_indicator_sum _ _ _ t
  -- Step 2: a.e. pointwise bound
  set F : Finset ℝ := I.items.image I.arrival ∪ (output I γ tie).toFinset.image MatchEvent.time
    with hF
  have hgood : ∀ t, t ∉ F →
      (((output I γ tie).filter (fun ev =>
        decide (I.arrival (.inl ev.request) ≤ t ∧ t < ev.time))).length : ENNReal) ≤
      ENNReal.ofReal (∑ e ∈ Mstar, (WB_h1 I e t + WB_g I γ e t)) := by
    intro t htF
    by_cases ht0 : t < 0
    · have : (output I γ tie).filter (fun ev =>
          decide (I.arrival (.inl ev.request) ≤ t ∧ t < ev.time)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro ev hev
        have := hareq ev hev
        simp only [decide_eq_true_eq, not_and, not_lt]
        intro h; linarith
      rw [this]; simp
    · have ht0' : 0 ≤ t := le_of_not_gt ht0
      have hst : stable I γ tie t := ⟨ht0',
        fun v hv hvt => htF (Finset.mem_union_left _ (Finset.mem_image.2 ⟨v, hv, hvt⟩)),
        fun e he het => htF (Finset.mem_union_right _
          (Finset.mem_image.2 ⟨e, List.mem_toFinset.2 he, het⟩))⟩
      have hpw : ((freeAt I γ tie t).card : ℝ) ≤ ∑ e ∈ Mstar, (WB_h1 I e t + WB_g I γ e t) :=
        Proof.pointwise I γ hγ tie Mstar hMstar t hst
      set L := (output I γ tie).filter (fun ev =>
        decide (I.arrival (.inl ev.request) ≤ t ∧ t < ev.time)) with hL
      have hnd : (L.map MatchEvent.request).Nodup :=
        hfeas.2.1.sublist (List.filter_sublist.map _)
      have hsub : (L.map MatchEvent.request).toFinset ⊆ freeAt I γ tie t := by
        intro r hr
        rw [List.mem_toFinset, List.mem_map] at hr
        obtain ⟨ev, hev, rfl⟩ := hr
        rw [hL, List.mem_filter, decide_eq_true_eq] at hev
        exact (Proof.stable_facts I γ hγ tie t ht0').2.2.2.2.2 ev hev.1 hev.2.1 hev.2.2
      have hlen : L.length ≤ (freeAt I γ tie t).card := by
        calc L.length = (L.map MatchEvent.request).length := (List.length_map _).symm
          _ = (L.map MatchEvent.request).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
          _ ≤ _ := Finset.card_le_card hsub
      calc (L.length : ENNReal) ≤ ((freeAt I γ tie t).card : ENNReal) := by exact_mod_cast hlen
        _ = ENNReal.ofReal ((freeAt I γ tie t).card : ℝ) := (ENNReal.ofReal_natCast _).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal hpw
  have hae : ∀ᵐ t ∂(volume : Measure ℝ),
      (((output I γ tie).filter (fun ev =>
        decide (I.arrival (.inl ev.request) ≤ t ∧ t < ev.time))).length : ENNReal) ≤
      ENNReal.ofReal (∑ e ∈ Mstar, (WB_h1 I e t + WB_g I γ e t)) := by
    rw [ae_iff]
    refine measure_mono_null (fun t ht => ?_) (F.finite_toSet.measure_zero _)
    by_contra hFt
    exact ht (hgood t hFt)
  -- Step 3: integrate the bound
  have hc : ∀ e, 0 ≤ (γ + 1) * edgeDistance I e := fun e =>
    mul_nonneg (by linarith) (WB_edgeDistance_nonneg I e)
  have hL0 : 0 ≤ (γ + 1) * OPT I := mul_nonneg (by linarith) hOPT0
  have hint : ∫⁻ t, ENNReal.ofReal (∑ e ∈ Mstar, (WB_h1 I e t + WB_g I γ e t)) ≤
      ∑ e ∈ Mstar, (ENNReal.ofReal (edgeDistance I e) +
        ENNReal.ofReal ((γ + 1) * OPT I / (I.size : ℕ) +
          (γ + 1) * edgeDistance I e * Real.log (I.size : ℕ))) := by
    have hpt : ∀ t, ENNReal.ofReal (∑ e ∈ Mstar, (WB_h1 I e t + WB_g I γ e t)) =
        ∑ e ∈ Mstar, (ENNReal.ofReal (WB_h1 I e t) + ENNReal.ofReal (WB_g I γ e t)) := by
      intro t
      rw [ENNReal.ofReal_sum_of_nonneg (fun e _ =>
        add_nonneg (WB_h1_nonneg I e t) (WB_g_nonneg I γ hγ e t))]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      exact ENNReal.ofReal_add (WB_h1_nonneg I e t) (WB_g_nonneg I γ hγ e t)
    simp_rw [hpt]
    rw [lintegral_finsetSum (f := fun e t => ENNReal.ofReal (WB_h1 I e t) + ENNReal.ofReal (WB_g I γ e t)) _ (fun e _ =>
      ((ENNReal.measurable_ofReal.comp (WB_h1_meas I e)).add
        (ENNReal.measurable_ofReal.comp (WB_g_meas I γ e)) :
          Measurable fun t => ENNReal.ofReal (WB_h1 I e t) + ENNReal.ofReal (WB_g I γ e t)))]
    refine Finset.sum_le_sum (fun e _ => ?_)
    rw [lintegral_add_left (f := fun t => ENNReal.ofReal (WB_h1 I e t)) (ENNReal.measurable_ofReal.comp (WB_h1_meas I e))]
    refine add_le_add (WB_h1_lintegral I e) ?_
    exact Proof.charge_integral (I.arrival (.inl e.1)) ((γ + 1) * OPT I)
      ((γ + 1) * edgeDistance I e) I.size hL0 (hc e) hm
  have hsum : ∑ e ∈ Mstar, (ENNReal.ofReal (edgeDistance I e) +
        ENNReal.ofReal ((γ + 1) * OPT I / (I.size : ℕ) +
          (γ + 1) * edgeDistance I e * Real.log (I.size : ℕ))) =
      ENNReal.ofReal ((1 + (γ + 1) * (1 + Real.log (I.size : ℝ))) * OPT I) := by
    have hnn : ∀ e ∈ Mstar, 0 ≤ (γ + 1) * OPT I / (I.size : ℕ) +
        (γ + 1) * edgeDistance I e * Real.log (I.size : ℕ) := fun e _ =>
      add_nonneg (div_nonneg hL0 hmR.le) (mul_nonneg (hc e) hlog)
    rw [← Finset.sum_congr rfl (fun e he => (ENNReal.ofReal_add (WB_edgeDistance_nonneg I e)
      (hnn e he))), ← ENNReal.ofReal_sum_of_nonneg (fun e he =>
        add_nonneg (WB_edgeDistance_nonneg I e) (hnn e he))]
    congr 1
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul,
      ← Finset.sum_mul, ← Finset.mul_sum]
    have hD : ∑ e ∈ Mstar, edgeDistance I e = OPT I := by rw [hOPT]; rfl
    rw [hD]
    field_simp
    try ring
  have hfin := h1.trans_le ((lintegral_mono_ae hae).trans (hint.trans_eq hsum))
  have hB : 0 ≤ (1 + (γ + 1) * (1 + Real.log (I.size : ℝ))) * OPT I := by
    have : 0 ≤ γ + 1 := by linarith
    positivity
  exact (ENNReal.ofReal_le_ofReal_iff hB).1 hfin

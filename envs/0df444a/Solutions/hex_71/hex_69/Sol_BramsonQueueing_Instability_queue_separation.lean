-- Prove2me | solution 1 for BramsonQueueing.Instability.queue_separation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:15:49.493057+00:00
-- url     : https://prove2.me/submissions/aa342fd2-a937-470d-a644-3507c2eb2940

import Mathlib
import Definitions.hex_90.hex_f2.Def_BramsonQueueing_Instability_LuKumarRun
import Theorems.hex_b6.hex_ff.Thm_BramsonQueueing_Instability_no_simultaneous_completions

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace BQ2_SEP
open BramsonQueueing.Instability

lemma right_const {f : ℝ → (Fin 4 → ℕ)} {t : ℝ}
    (h : ContinuousWithinAt f (Ici t) t) : ∃ u > t, ∀ s ∈ Ico t u, f s = f t := by
  have h1 : f ⁻¹' {f t} ∈ 𝓝[≥] t := h (IsOpen.mem_nhds (isOpen_discrete _) (mem_singleton _))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 h1
  exact ⟨u, hu, fun s hs => hsub hs⟩

lemma left_const {F : ℝ → ℕ} (hF : MonotoneOn F (Ici 0)) {t : ℝ} (ht : 0 < t) :
    ∃ s₀, 0 ≤ s₀ ∧ s₀ < t ∧ ∀ s ∈ Ico s₀ t, F s = F s₀ := by
  classical
  have hex : ∃ n, ∃ s, 0 ≤ s ∧ s < t ∧ F t - F s = n := ⟨_, 0, le_rfl, ht, rfl⟩
  obtain ⟨s₀, h0, hlt, heq⟩ := Nat.find_spec hex
  refine ⟨s₀, h0, hlt, fun s hs => ?_⟩
  have hs0 : 0 ≤ s := le_trans h0 hs.1
  have hmin := Nat.find_min' hex ⟨s, hs0, hs.2, rfl⟩
  have m1 : F s₀ ≤ F s := hF (mem_Ici.2 h0) (mem_Ici.2 hs0) hs.1
  have m2 : F s ≤ F t := hF (mem_Ici.2 hs0) (mem_Ici.2 ht.le) hs.2.le
  omega

lemma rate_bound (z : Fin 4 → ℕ) (k : Fin 4) : 0 ≤ serviceRate z k ∧ serviceRate z k ≤ 1 := by
  unfold serviceRate; split_ifs <;> norm_num

section
variable {Ω : Type*} [MeasureSpace Ω] {d : LuKumarParameters} {p : LuKumarPrimitives Ω d}
    {z₀ : Fin 4 → ℕ}

lemma rate_meas (r : LuKumarRun p z₀) (ω : Ω) (k : Fin 4) :
    Measurable (fun s => serviceRate (r.Z s ω) k) := by
  have h1 : Measurable (fun s : ℝ => r.Z s ω) :=
    r.queue_measurable.comp (measurable_prodMk_right (y := ω))
  exact (measurable_of_countable (fun z : Fin 4 → ℕ => serviceRate z k)).comp h1

lemma rate_ii (r : LuKumarRun p z₀) (ω : Ω) (k : Fin 4) (a b : ℝ) :
    IntervalIntegrable (fun s => serviceRate (r.Z s ω) k) volume a b := by
  refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun
    (rate_meas r ω k).aestronglyMeasurable (ae_of_all _ fun s => ?_)
  have := rate_bound (r.Z s ω) k
  simp only [Real.norm_eq_abs, abs_of_nonneg this.1, norm_one]
  exact this.2

lemma alloc_const_of_rate_zero (r : LuKumarRun p z₀) (ω : Ω) (k : Fin 4) {s t : ℝ}
    (hst : s ≤ t) (hz : ∀ s' ∈ Ico s t, serviceRate (r.Z s' ω) k = 0) :
    allocatedTime r.toQueueingPaths k t ω = allocatedTime r.toQueueingPaths k s ω := by
  unfold allocatedTime
  rw [← intervalIntegral.integral_add_adjacent_intervals (rate_ii r ω k 0 s) (rate_ii r ω k s t)]
  have : ∫ x in s..t, serviceRate (r.Z x ω) k = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ))]
    · simp
    · filter_upwards [(Set.countable_singleton t).ae_notMem volume] with x hx hxI
      rw [uIoc_of_le hst] at hxI
      exact hz x ⟨hxI.1.le, lt_of_le_of_ne hxI.2 (by simpa using hx)⟩
  rw [this, add_zero]

lemma S_mono (p : LuKumarPrimitives Ω d) (ω : Ω) (k : Fin 4) (hV : ∀ n, 0 < p.V k n ω)
    {m n : ℕ} (h : m ≤ n) : serviceSum p k m ω ≤ serviceSum p k n ω := by
  unfold serviceSum
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun i _ _ => (hV i).le)

lemma S_pos (p : LuKumarPrimitives Ω d) (ω : Ω) (k : Fin 4) (hV : ∀ n, 0 < p.V k n ω)
    {n : ℕ} (hn : 1 ≤ n) : 0 < serviceSum p k n ω :=
  lt_of_lt_of_le (by simp [serviceSum, hV 0]) (S_mono p ω k hV hn)

lemma jump_rate (r : LuKumarRun p z₀) (ω : Ω) (k : Fin 4) (hV : ∀ n, 0 < p.V k n ω)
    (hclock : ∀ t : ℝ, 0 ≤ t →
      serviceSum p k (r.C k t ω) ω ≤ allocatedTime r.toQueueingPaths k t ω ∧
      allocatedTime r.toQueueingPaths k t ω < serviceSum p k (r.C k t ω + 1) ω)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hZ : ∀ s' ∈ Ico s t, r.Z s' ω = r.Z s ω)
    (hC : r.C k s ω < r.C k t ω) :
    serviceRate (r.Z s ω) k ≠ 0 := by
  intro h0
  have := alloc_const_of_rate_zero r ω k hst (fun s' hs' => by rw [hZ s' hs', h0])
  have h1 := (hclock s hs).2
  have h2 := (hclock t (hs.trans hst)).1
  have h3 := S_mono p ω k hV (Nat.succ_le_of_lt hC)
  linarith

lemma rate0_ne (z : Fin 4 → ℕ) (h : serviceRate z 0 ≠ 0) : z 3 = 0 := by
  by_contra hc; apply h; simp [serviceRate, hc]

lemma rate2_ne (z : Fin 4 → ℕ) (h : serviceRate z 2 ≠ 0) : z 1 = 0 := by
  by_contra hc; apply h; simp [serviceRate, hc]

theorem main_path (r : LuKumarRun p z₀) (ω : Ω)
    (hdyn : (∀ k, r.C k 0 ω = 0) ∧
      (∀ k, MonotoneOn (fun t => r.C k t ω) (Set.Ici 0)) ∧
      (∀ t : ℝ, 0 ≤ t → ContinuousWithinAt (fun s => r.Z s ω) (Set.Ici t) t) ∧
      (∀ (k : Fin 4) (t : ℝ), 0 ≤ t → ContinuousWithinAt (fun s => r.C k s ω) (Set.Ici t) t) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ k,
        r.Z t ω k + r.C k t ω = z₀ k + classArrivals p r.toQueueingPaths k t ω) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ k,
        serviceSum p k (r.C k t ω) ω ≤ allocatedTime r.toQueueingPaths k t ω ∧
        allocatedTime r.toQueueingPaths k t ω < serviceSum p k (r.C k t ω + 1) ω))
    (hV : ∀ k n, 0 < p.V k n ω)
    (hnsc : ∀ k l : Fin 4, k ≠ l → ∀ t : ℝ, 0 < t →
      ¬ ((∀ s ∈ Set.Ico (0 : ℝ) t, r.C k s ω < r.C k t ω) ∧
         (∀ s ∈ Set.Ico (0 : ℝ) t, r.C l s ω < r.C l t ω))) :
    tauZero r ω < ⊤ ∧
      ∀ t : ℝ, 0 ≤ t → tauZero r ω ≤ ENNReal.ofReal t →
        r.Z t ω 1 = 0 ∨ r.Z t ω 3 = 0 := by
  obtain ⟨_, hmono, hZrc, _, hcons, hclock⟩ := hdyn

  have hfin : tauZero r ω < ⊤ := by
    by_contra hcon
    rw [not_lt, top_le_iff] at hcon
    have hall : ∀ t : ℝ, 0 ≤ t → r.Z t ω 1 ≠ 0 ∧ r.Z t ω 3 ≠ 0 := by
      intro t ht
      by_contra hc
      have : tauZero r ω ≤ ENNReal.ofReal t := by
        apply sInf_le
        refine ⟨t, ht, rfl, ?_⟩
        tauto
      rw [hcon] at this
      exact ENNReal.ofReal_ne_top (top_le_iff.1 this)
    have ha0 : ∀ t : ℝ, 0 ≤ t → allocatedTime r.toQueueingPaths 0 t ω = 0 := by
      intro t ht
      unfold allocatedTime
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
      · simp
      · intro x hx
        rw [uIcc_of_le ht] at hx
        simp [serviceRate, (hall x hx.1).2]
    have ha1 : ∀ t : ℝ, 0 ≤ t → allocatedTime r.toQueueingPaths 1 t ω = t := by
      intro t ht
      unfold allocatedTime
      rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ))]
      · simp
      · intro x hx
        rw [uIcc_of_le ht] at hx
        simp [serviceRate, Nat.pos_of_ne_zero (hall x hx.1).1]
    have hC0z : ∀ t : ℝ, 0 ≤ t → r.C 0 t ω = 0 := by
      intro t ht
      by_contra hne
      have h1 := (hclock t ht 0).1
      rw [ha0 t ht] at h1
      have := S_pos p ω 0 (hV 0) (n := r.C 0 t ω) (Nat.one_le_iff_ne_zero.2 hne)
      linarith
    have hT : 0 ≤ serviceSum p 1 (z₀ 1 + 1) ω := (S_pos p ω 1 (hV 1) (by omega)).le
    have hc := hcons _ hT 1
    simp [classArrivals, hC0z _ hT] at hc
    have hcl := (hclock _ hT 1).2
    rw [ha1 _ hT] at hcl
    have := S_mono p ω 1 (hV 1)
      (show r.C 1 (serviceSum p 1 (z₀ 1 + 1) ω) ω + 1 ≤ z₀ 1 + 1 by omega)
    linarith

  set τ := (tauZero r ω).toReal with hτdef
  have hτ0 : 0 ≤ τ := ENNReal.toReal_nonneg
  have hτeq : tauZero r ω = ENNReal.ofReal τ := (ENNReal.ofReal_toReal hfin.ne).symm
  have hle : ∀ t : ℝ, 0 ≤ t → (r.Z t ω 1 = 0 ∨ r.Z t ω 3 = 0) → τ ≤ t := fun t ht hP =>
    ENNReal.toReal_le_of_le_ofReal ht (sInf_le ⟨t, ht, rfl, hP⟩)
  have hPτ : r.Z τ ω 1 = 0 ∨ r.Z τ ω 3 = 0 := by
    obtain ⟨u, hu, hconst⟩ := right_const (hZrc τ hτ0)
    have hu' : τ < u := hu
    have : tauZero r ω < ENNReal.ofReal u := by
      rw [hτeq]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hu'
    unfold tauZero at this
    obtain ⟨s, ⟨t, ht, rfl, hP⟩, hlt⟩ := sInf_lt_iff.1 this
    have htu : t < u := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).1 hlt
    have := hconst t ⟨hle t ht hP, htu⟩
    rw [← this]; exact hP

  refine ⟨hfin, fun t ht htle => ?_⟩
  have hτt : τ ≤ t := ENNReal.toReal_le_of_le_ofReal ht htle
  by_contra hnot
  set F := {x : ℝ | τ ≤ x ∧ ¬ (r.Z x ω 1 = 0 ∨ r.Z x ω 3 = 0)} with hFdef
  have hFne : F.Nonempty := ⟨t, hτt, hnot⟩
  have hFbdd : BddBelow F := ⟨τ, fun x hx => hx.1⟩
  set t' := sInf F with ht'def
  have ht'τ : τ ≤ t' := le_csInf hFne (fun x hx => hx.1)
  have hlb : ∀ x ∈ F, t' ≤ x := fun x hx => csInf_le hFbdd hx
  by_cases hP' : r.Z t' ω 1 = 0 ∨ r.Z t' ω 3 = 0
  · obtain ⟨u, hu, hconst⟩ := right_const (hZrc t' (hτ0.trans ht'τ))
    have hu' : t' < u := hu
    obtain ⟨x, hxF, hxlt⟩ := Real.lt_sInf_add_pos hFne (sub_pos.2 hu')
    have := hconst x ⟨hlb x hxF, by linarith⟩
    exact hxF.2 (by rw [this]; exact hP')
  · have hne : t' ≠ τ := fun h => hP' (h ▸ hPτ)
    have hτlt : τ < t' := lt_of_le_of_ne ht'τ (Ne.symm hne)
    have ht'pos : 0 < t' := lt_of_le_of_lt hτ0 hτlt
    have hAm : Monotone (fun s => p.A s ω) := p.poisson.2.1 ω
    have hmonoF : MonotoneOn (fun s => p.A s ω + r.C 0 s ω + r.C 1 s ω + r.C 2 s ω + r.C 3 s ω)
        (Ici 0) := by
      intro a ha b hb hab
      have e0 := hmono 0 ha hb hab
      have e1 := hmono 1 ha hb hab
      have e2 := hmono 2 ha hb hab
      have e3 := hmono 3 ha hb hab
      have eA := hAm hab
      simp only at e0 e1 e2 e3 eA ⊢
      omega
    obtain ⟨s₀, hs₀, hs₀t, hconst⟩ := left_const hmonoF ht'pos
    set s := max s₀ τ with hsdef
    have hs0 : 0 ≤ s := hs₀.trans (le_max_left _ _)
    have hst : s < t' := max_lt hs₀t hτlt
    have hPs : r.Z s ω 1 = 0 ∨ r.Z s ω 3 = 0 := by
      by_contra hc
      have := hlb s ⟨le_max_right _ _, hc⟩
      linarith
    have hcompconst : ∀ s' ∈ Ico s t', p.A s' ω = p.A s ω ∧ ∀ k, r.C k s' ω = r.C k s ω := by
      intro s' hs'
      have hs'0 : 0 ≤ s' := hs0.trans hs'.1
      have f1 := hconst s' ⟨(le_max_left _ _).trans hs'.1, hs'.2⟩
      have f2 := hconst s ⟨le_max_left _ _, hst⟩
      have e0 := hmono 0 hs0 hs'0 hs'.1
      have e1 := hmono 1 hs0 hs'0 hs'.1
      have e2 := hmono 2 hs0 hs'0 hs'.1
      have e3 := hmono 3 hs0 hs'0 hs'.1
      have eA := hAm hs'.1
      simp only at e0 e1 e2 e3 eA f1 f2
      refine ⟨by omega, fun k => ?_⟩
      fin_cases k <;> simp <;> omega
    have hZconst : ∀ s' ∈ Ico s t', r.Z s' ω = r.Z s ω := by
      intro s' hs'
      obtain ⟨hA, hC⟩ := hcompconst s' hs'
      have hs'0 : 0 ≤ s' := hs0.trans hs'.1
      have c0 := hC 0
      have c1 := hC 1
      have c2 := hC 2
      have c3 := hC 3
      funext k
      have e1 := hcons s' hs'0 k
      have e2 := hcons s hs0 k
      fin_cases k <;> simp [classArrivals] at e1 e2 ⊢ <;> omega
    have hpos : 0 < r.Z t' ω 1 ∧ 0 < r.Z t' ω 3 := by
      push Not at hP'
      exact ⟨Nat.pos_of_ne_zero hP'.1, Nat.pos_of_ne_zero hP'.2⟩
    have jump0 : r.Z s ω 1 = 0 → ∀ x ∈ Ico (0:ℝ) t', r.C 0 x ω < r.C 0 t' ω := by
      intro h x hx
      have e1 := hcons s hs0 1
      have e2 := hcons t' ht'pos.le 1
      simp [classArrivals] at e1 e2
      have m1 := hmono 1 hs0 ht'pos.le hst.le
      simp only at m1
      have hxs : r.C 0 x ω ≤ r.C 0 s ω := by
        rcases le_or_gt x s with hxs | hxs
        · exact hmono 0 hx.1 hs0 hxs
        · exact ((hcompconst x ⟨hxs.le, hx.2⟩).2 0).le
      have := hpos.1
      omega
    have jump2 : r.Z s ω 3 = 0 → ∀ x ∈ Ico (0:ℝ) t', r.C 2 x ω < r.C 2 t' ω := by
      intro h x hx
      have e1 := hcons s hs0 3
      have e2 := hcons t' ht'pos.le 3
      simp [classArrivals] at e1 e2
      have m1 := hmono 3 hs0 ht'pos.le hst.le
      simp only at m1
      have hxs : r.C 2 x ω ≤ r.C 2 s ω := by
        rcases le_or_gt x s with hxs | hxs
        · exact hmono 2 hx.1 hs0 hxs
        · exact ((hcompconst x ⟨hxs.le, hx.2⟩).2 2).le
      have := hpos.2
      omega
    have rate0 : r.Z s ω 1 = 0 → r.Z s ω 3 = 0 := fun h =>
      rate0_ne _ (jump_rate r ω 0 (hV 0) (fun t ht => hclock t ht 0) hs0 hst.le hZconst
        (jump0 h s ⟨hs0, hst⟩))
    have rate2 : r.Z s ω 3 = 0 → r.Z s ω 1 = 0 := fun h =>
      rate2_ne _ (jump_rate r ω 2 (hV 2) (fun t ht => hclock t ht 2) hs0 hst.le hZconst
        (jump2 h s ⟨hs0, hst⟩))
    have both : r.Z s ω 1 = 0 ∧ r.Z s ω 3 = 0 := by
      rcases hPs with h | h
      · exact ⟨h, rate0 h⟩
      · exact ⟨rate2 h, h⟩
    exact hnsc 0 2 (by decide) t' ht'pos ⟨jump0 both.1, jump2 both.2⟩

end
end BQ2_SEP

open BramsonQueueing.Instability in
theorem solution {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {d : LuKumarParameters} {p : LuKumarPrimitives Ω d}
    {z₀ : Fin 4 → ℕ} (r : LuKumarRun p z₀) :
    ∀ᵐ ω, tauZero r ω < ⊤ ∧
      ∀ t : ℝ, 0 ≤ t → tauZero r ω ≤ ENNReal.ofReal t →
        r.Z t ω 1 = 0 ∨ r.Z t ω 3 = 0 := by
  filter_upwards [r.dynamics, p.service_positive, no_simultaneous_completions r]
    with ω hdyn hV hnsc
  exact BQ2_SEP.main_path r ω hdyn hV hnsc

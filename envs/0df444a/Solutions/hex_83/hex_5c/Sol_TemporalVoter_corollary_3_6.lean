-- Prove2me | solution 1 for TemporalVoter.corollary_3_6
-- status  : ACCEPTED   (prove)
-- author  : @holgerdell
-- created : 2026-12-04T11:48:23.599189+00:00
-- url     : https://prove2.me/submissions/1283f19d-85c5-43eb-8c7e-70ed7abdbd62

import Theorems.hex_92.hex_b6.Thm_TemporalVoter_lemma_3_5
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Intervals

open MeasureTheory ProbabilityTheory TemporalVoter Finset Preorder
open scoped Classical

noncomputable section

namespace TemporalVoter

variable {V : Type} [Fintype V]

private def candidates (T : TemporalGraph V) (Δ : ℕ → ℕ) (j : ℕ) (ω : ℕ → V → Fin 2) : Set ℕ :=
  {t | stoppingTimes T Δ j ω ≤ t ∧
    (T.vol (minoritySet T (ω t)) ∉
      Set.Icc (T.vol (minoritySet T (ω (stoppingTimes T Δ j ω))) / 2)
        (3 * T.vol (minoritySet T (ω (stoppingTimes T Δ j ω))) / 2) ∨
      minoritySet T (ω t) = ∅)} ∪ {Iplus Δ j + 1}

private theorem stop_mem (T : TemporalGraph V) (Δ : ℕ → ℕ) (j : ℕ) (ω : ℕ → V → Fin 2) :
    stoppingTimes T Δ (j + 1) ω ∈ candidates T Δ j ω :=
  Nat.sInf_mem ⟨Iplus Δ j + 1, Or.inr rfl⟩

private theorem stop_le_of_mem (T : TemporalGraph V) (Δ : ℕ → ℕ) (j : ℕ)
    (ω : ℕ → V → Fin 2) {n : ℕ} (hn : n ∈ candidates T Δ j ω) :
    stoppingTimes T Δ (j + 1) ω ≤ n := Nat.sInf_le hn

private theorem stop_cap (T : TemporalGraph V) (Δ : ℕ → ℕ) (j : ℕ) (ω : ℕ → V → Fin 2) :
    stoppingTimes T Δ (j + 1) ω ≤ Iplus Δ j + 1 :=
  stop_le_of_mem T Δ j ω (Or.inr rfl)

private theorem stop_mono_succ (T : TemporalGraph V) (Δ : ℕ → ℕ) (j : ℕ)
    (ω : ℕ → V → Fin 2) : stoppingTimes T Δ j ω ≤ stoppingTimes T Δ (j + 1) ω := by
  rcases stop_mem T Δ j ω with h | h
  · exact h.1
  · change stoppingTimes T Δ (j + 1) ω = Iplus Δ j + 1 at h
    rw [h]
    cases j with
    | zero => exact Nat.zero_le _
    | succ j =>
      refine (stop_cap T Δ j ω).trans ?_
      unfold Iplus Iminus
      rw [Finset.sum_range_succ (f := Δ)]
      omega

private theorem stop_prefix (T : TemporalGraph V) (Δ : ℕ → ℕ) (j c : ℕ)
    (ω η : ℕ → V → Fin 2) (hagree : ∀ i ≤ c, ω i = η i)
    (hω : stoppingTimes T Δ j ω ≤ c) : stoppingTimes T Δ j ω = stoppingTimes T Δ j η := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hb := (stop_mono_succ T Δ j ω).trans hω
    have he := ih hb
    have hmem (i : ℕ) (hi : i ≤ c) : i ∈ candidates T Δ j ω ↔ i ∈ candidates T Δ j η := by
      simp only [candidates, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        hagree i hi, hagree (stoppingTimes T Δ j ω) hb, ← he]
    have h₁ := stop_le_of_mem T Δ j η ((hmem _ hω).1 (stop_mem T Δ j ω))
    have h₂ := stop_le_of_mem T Δ j ω ((hmem _ (h₁.trans hω)).2 (stop_mem T Δ j η))
    exact le_antisymm h₂ h₁

private theorem measurable_prefix_event {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Fintype α] (c : ℕ) (E : Set (ℕ → α))
    (hE : ∀ ω η, (∀ i ≤ c, ω i = η i) → (ω ∈ E ↔ η ∈ E)) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ => α) c] E := by
  rw [Filtration.piLE_eq_comap_frestrictLe]
  refine ⟨(frestrictLe c) '' E, MeasurableSet.of_discrete, ?_⟩
  ext ω
  change (∃ η ∈ E, frestrictLe c η = frestrictLe c ω) ↔ ω ∈ E
  constructor
  · rintro ⟨η, hη, he⟩
    apply (hE η ω ?_).1 hη
    intro i hi
    exact congrFun he (⟨i, Finset.mem_Iic.2 hi⟩ : ↥(Finset.Iic c))
  · intro hω
    exact ⟨ω, hω, rfl⟩

private theorem stop_isStoppingTime (T : TemporalGraph V) (Δ : ℕ → ℕ) (j : ℕ) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => V → Fin 2))
      (fun ω => (stoppingTimes T Δ j ω : WithTop ℕ)) := by
  intro c
  apply measurable_prefix_event
  intro ω η hagree
  change (↑(stoppingTimes T Δ j ω) : WithTop ℕ) ≤ ↑c ↔
    (↑(stoppingTimes T Δ j η) : WithTop ℕ) ≤ ↑c
  have hcoe (n m : ℕ) : (n : WithTop ℕ) ≤ (m : WithTop ℕ) ↔ n ≤ m := WithTop.coe_le_coe
  rw [hcoe, hcoe]
  constructor
  · intro hω
    rwa [← stop_prefix T Δ j c ω η hagree hω]
  · intro hη
    rwa [← stop_prefix T Δ j c η ω (fun i hi => (hagree i hi).symm) hη]

private theorem stoppedHistory_measurable (T : TemporalGraph V) (Δ : ℕ → ℕ) (j tj : ℕ)
    (h : ℕ → V → Fin 2) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ => V → Fin 2) tj]
      (stoppedHistoryEvent T Δ j tj h) := by
  apply measurable_prefix_event
  intro ω η hagree
  constructor
  · rintro ⟨hω, hp⟩
    exact ⟨(stop_prefix T Δ j tj ω η hagree hω.le).symm.trans hω,
      fun i hi => (hagree i hi).symm.trans (hp i hi)⟩
  · rintro ⟨hη, hp⟩
    exact ⟨(stop_prefix T Δ j tj η ω (fun i hi => (hagree i hi).symm) hη.le).symm.trans hη,
      fun i hi => (hagree i hi).trans (hp i hi)⟩

end TemporalVoter

private theorem integrable_eval {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Fintype α] (P : Measure (ℕ → α)) [IsFiniteMeasure P] (t : ℕ) (f : α → ℝ) :
    Integrable (fun ω => f (ω t)) P := by
  have heval : Measurable (fun ω : ℕ → α => ω t) := measurable_pi_apply _
  exact (Integrable.of_finite (μ := P.map _) (f := f)).comp_measurable heval

private theorem integral_le_of_history {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Fintype α] (P : Measure (ℕ → α)) [IsFiniteMeasure P] (t : ℕ)
    (A : Set (ℕ → α)) (hA : ∀ ω η, (∀ i ≤ t, ω i = η i) → (ω ∈ A ↔ η ∈ A))
    (f g : (ℕ → α) → ℝ) (hf : Integrable f P) (hg : Integrable g P)
    (hstep : ∀ η ∈ A, 0 < P (historyEvent t η) →
      (∫ ω, f ω ∂P[|historyEvent t η]) ≤ ∫ ω, g ω ∂P[|historyEvent t η]) :
    (∫ ω in A, f ω ∂P) ≤ ∫ ω in A, g ω ∂P := by
  let B (p : ↥(Finset.Iic t) → α) := A ∩ (frestrictLe t) ⁻¹' {p}
  have hB (p) : MeasurableSet (B p) :=
    ((Filtration.piLE (X := fun _ : ℕ => α)).le t A (measurable_prefix_event t A hA)).inter
      ((measurable_frestrictLe _ : Measurable (frestrictLe t : (ℕ → α) → _))
        (MeasurableSet.singleton p))
  have hdisj : Pairwise (fun p q => Disjoint (B p) (B q)) := by
    intro p q hpq
    apply Set.disjoint_left.2
    intro ω hωp hωq
    exact hpq (hωp.2.symm.trans hωq.2)
  have hcover : (⋃ p, B p) = A := by
    ext ω
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨_, hw⟩ => hw.1, fun hw => ⟨frestrictLe t ω, hw, rfl⟩⟩
  rw [← hcover, integral_iUnion_fintype hB hdisj (fun _ => hf.integrableOn),
    integral_iUnion_fintype hB hdisj (fun _ => hg.integrableOn)]
  apply Finset.sum_le_sum
  intro p _
  by_cases hp : (B p).Nonempty
  · obtain ⟨η, hη⟩ := hp
    have hb : B p = historyEvent t η := by
      ext ω
      have he (hω : frestrictLe t ω = frestrictLe t η) : ∀ i ≤ t, ω i = η i :=
        fun i hi => congrFun hω (⟨i, Finset.mem_Iic.2 hi⟩ : ↥(Finset.Iic t))
      constructor
      · intro hω
        exact he (hω.2.trans hη.2.symm)
      · intro hω
        refine ⟨(hA ω η hω).2 hη.1, ?_⟩
        refine (show frestrictLe t ω = frestrictLe t η from ?_).trans hη.2
        funext i
        exact hω i (Finset.mem_Iic.mp i.2)
    rw [hb]
    by_cases hpos : 0 < P (historyEvent t η)
    · have hcond := hstep η hη.1 hpos
      simp only [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul] at hcond
      exact le_of_mul_le_mul_left hcond
        (ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top P _))
          (ENNReal.inv_ne_top.mpr hpos.ne'))
    · rw [Measure.restrict_eq_zero.mpr (le_antisymm (not_lt.mp hpos) bot_le), integral_zero_measure,
        integral_zero_measure]
  · simp [Set.not_nonempty_iff_eq_empty.mp hp]

private theorem telescoping (A : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    (∑ t ∈ Finset.Ico a b, (A (t + 1) - A t)) = A b - A a := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    simp [ha]
  | succ b ih =>
    by_cases h : a ≤ b
    · rw [Finset.sum_Ico_succ_top h, ih h]
      ring
    · have hh : b + 1 = a := by omega
      change (∑ t ∈ Finset.Ico a (b + 1), (A (t + 1) - A t)) = A (b + 1) - A a
      simp [hh]

private theorem degree_nonneg {V : Type} [Fintype V] (T : TemporalGraph V) : 0 ≤ T.dmin :=
  Real.iInf_nonneg fun _ => Nat.cast_nonneg _

private theorem vol_pos_of_ne_empty {V : Type} [Fintype V] (T : TemporalGraph V) (S : Finset V)
    (hS : S ≠ ∅) : 0 < T.vol S := by
  obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hS
  exact (by exact_mod_cast T.one_le_d v : (0 : ℝ) < T.d v).trans_le
    (Finset.single_le_sum (fun _ _ => Nat.cast_nonneg _) hv)

private theorem drift_constant (v w : ℝ) (_hv : 0 < v) (hw : 0 < w) (hvw : w ≤ 3 * v / 2) :
    32 * Real.sqrt w ^ 3 ≤ 24 * Real.sqrt 6 * Real.sqrt v ^ 3 := by
  have hroot : Real.sqrt w ≤ Real.sqrt (3 / 2) * Real.sqrt v := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    apply Real.sqrt_le_sqrt
    linarith
  have hh : (32 : ℝ) * Real.sqrt (3 / 2) ^ 3 = 24 * Real.sqrt 6 := by
    have h₁ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2)
    have h₂ : (2 : ℝ) * Real.sqrt (3 / 2) = Real.sqrt 6 := by
      calc
        (2 : ℝ) * Real.sqrt (3 / 2) = Real.sqrt (2 ^ 2) * Real.sqrt (3 / 2) := by
          rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        _ = Real.sqrt 6 := by
          rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2)]
          norm_num
    calc
      32 * Real.sqrt (3 / 2) ^ 3 = 48 * Real.sqrt (3 / 2) := by
        rw [pow_succ, h₁]
        ring
      _ = 24 * Real.sqrt 6 := by linarith
  calc
    32 * Real.sqrt w ^ 3 ≤ 32 * (Real.sqrt (3 / 2) * Real.sqrt v) ^ 3 := by gcongr
    _ = _ := by rw [mul_pow, ← mul_assoc, hh]

theorem solution {V : Type} [Fintype V] (T : TemporalGraph V) (σ₀ : V → Fin 2)
    (Δ : ℕ → ℕ) (_hΔ : ∀ j, 1 ≤ Δ j) (j tj : ℕ) (h : ℕ → V → Fin 2)
    (hpos : 0 < voterLaw T 2 σ₀ (stoppedHistoryEvent T Δ j tj h)) :
    ∫ ω, (psi T (minoritySet T (ω (stoppingTimes T Δ (j + 1) ω))) - psi T (minoritySet T (h tj)))
        ∂(voterLaw T 2 σ₀)[|stoppedHistoryEvent T Δ j tj h] ≤
      -(T.dmin / (24 * Real.sqrt 6 * psi T (minoritySet T (h tj)) ^ 3)) *
        ∫ ω, (∑ t ∈ Finset.Ico tj (stoppingTimes T Δ (j + 1) ω), T.cut t (minoritySet T (ω t)))
          ∂(voterLaw T 2 σ₀)[|stoppedHistoryEvent T Δ j tj h] := by
  let P := voterLaw T 2 σ₀
  let E := stoppedHistoryEvent T Δ j tj h
  let τ := stoppingTimes T Δ (j + 1)
  let M := Iplus Δ j + 1
  let W (t : ℕ) (ω : ℕ → V → Fin 2) := T.vol (minoritySet T (ω t))
  let Ψ (t : ℕ) (ω : ℕ → V → Fin 2) := psi T (minoritySet T (ω t))
  let C (t : ℕ) (ω : ℕ → V → Fin 2) := T.cut t (minoritySet T (ω t))
  let K := T.dmin / (24 * Real.sqrt 6 * Ψ tj h ^ 3)
  let A (t : ℕ) := {ω ∈ E | t < τ ω}
  let f (t : ℕ) (ω : ℕ → V → Fin 2) := Ψ (t + 1) ω - Ψ t ω
  let g (t : ℕ) (ω : ℕ → V → Fin 2) := -K * C t ω
  have : IsProbabilityMeasure P := by unfold P voterLaw; infer_instance
  have hE : MeasurableSet E :=
    (Filtration.piLE (X := fun _ : ℕ => V → Fin 2)).le tj E (stoppedHistory_measurable T Δ j tj h)
  have hτlo (ω : ℕ → V → Fin 2) (hω : ω ∈ E) : tj ≤ τ ω :=
    hω.1 ▸ stop_mono_succ T Δ j ω
  have hprefix (t) (ht : tj ≤ t) (ω η : ℕ → V → Fin 2)
      (hag : ∀ i ≤ t, ω i = η i) : ω ∈ A t ↔ η ∈ A t := by
    have hforward (p q : ℕ → V → Fin 2) (hpq : ∀ i ≤ t, p i = q i)
        (hp : p ∈ A t) : q ∈ A t := by
      have hl : stoppingTimes T Δ j p ≤ t := hp.1.1.symm ▸ ht
      refine ⟨⟨(stop_prefix T Δ j t p q hpq hl).symm.trans hp.1.1, ?_⟩, ?_⟩
      · exact fun i hi => (hpq i (hi.trans ht)).symm.trans (hp.1.2 i hi)
      · by_contra! hq
        have he := stop_prefix T Δ (j + 1) t q p (fun i hi => (hpq i hi).symm) hq
        exact (not_le_of_gt hp.2) (show stoppingTimes T Δ (j + 1) p ≤ t from he ▸ hq)
    exact ⟨hforward ω η hag, hforward η ω fun i hi => (hag i hi).symm⟩
  have hA (t) (ht : tj ≤ t) : MeasurableSet (A t) :=
    (Filtration.piLE (X := fun _ : ℕ => V → Fin 2)).le t (A t)
      (measurable_prefix_event t (A t) (hprefix t ht))
  have hband (t) (ht : tj ≤ t) (η : ℕ → V → Fin 2) (hη : η ∈ A t) :
      W t η ≤ 3 * W tj h / 2 ∧ minoritySet T (η t) ≠ ∅ := by
    have hb : (W t η) ∈ Set.Icc (W tj h / 2) (3 * W tj h / 2) ∧
        minoritySet T (η t) ≠ ∅ := by
      by_contra! hfails
      apply (not_le_of_gt hη.2)
      apply stop_le_of_mem T Δ j η
      apply Or.inl
      have hj : stoppingTimes T Δ j η = tj := hη.1.1
      refine ⟨hj.symm ▸ ht, ?_⟩
      change (W t η ∉ Set.Icc (W (stoppingTimes T Δ j η) η / 2)
        (3 * W (stoppingTimes T Δ j η) η / 2) ∨ minoritySet T (η t) = ∅)
      have hw : W (stoppingTimes T Δ j η) η = W tj h := by
        rw [hj]
        exact congrArg (fun y => T.vol (minoritySet T y)) (hη.1.2 tj le_rfl)
      rw [hw]
      by_cases hw' : W t η ∈ Set.Icc (W tj h / 2) (3 * W tj h / 2)
      · exact Or.inr (hfails hw')
      · exact Or.inl hw'
    exact ⟨hb.1.2, hb.2⟩
  have hΨ (R : Measure (ℕ → V → Fin 2)) [IsFiniteMeasure R] (t : ℕ) : Integrable (Ψ t) R :=
    integrable_eval R t (fun y => psi T (minoritySet T y))
  have hC (R : Measure (ℕ → V → Fin 2)) [IsFiniteMeasure R] (t : ℕ) : Integrable (C t) R :=
    integrable_eval R t (fun y => T.cut t (minoritySet T y))
  have hf (t) : Integrable (f t) P := (hΨ P (t + 1)).sub (hΨ P t)
  have hg (t) : Integrable (g t) P := (hC P t).const_mul _
  have hstep (t) (ht : tj ≤ t) :
      (∫ ω in A t, f t ω ∂P) ≤ ∫ ω in A t, g t ω ∂P := by
    apply integral_le_of_history P t (A t) (hprefix t ht) (f t) (g t) (hf t) (hg t)
    intro η hη hH
    let H := historyEvent t η
    let R := P[|H]
    have : IsProbabilityMeasure R := cond_isProbabilityMeasure hH.ne'
    have hHmeas : MeasurableSet H :=
      (Filtration.piLE (X := fun _ : ℕ => V → Fin 2)).le t H
        (measurable_prefix_event t H (fun ω p hp =>
          ⟨fun hω i hi => (hp i hi).symm.trans (hω i hi),
            fun hp' i hi => (hp i hi).trans (hp' i hi)⟩))
    have hae : ∀ᵐ ω ∂ R, ω t = η t := Measure.ae_smul_measure
      ((ae_restrict_mem (μ := P) hHmeas).mono fun _ hω => hω t le_rfl) (P H)⁻¹
    have hcur : (∫ ω, Ψ t ω ∂ R) = Ψ t η := by
      rw [integral_congr_ae (hae.mono fun _ hω => congrArg (fun y => psi T (minoritySet T y)) hω)]
      simp [Ψ]
    have hcut : (∫ ω, g t ω ∂ R) = -K * C t η := by
      rw [integral_congr_ae (hae.mono fun _ hω => congrArg
        (fun y => -K * T.cut t (minoritySet T y)) hω)]
      simp [C]
    obtain ⟨hW, hs⟩ := hband t ht η hη
    have hw : 0 < W t η := vol_pos_of_ne_empty T _ hs
    have hv : 0 < W tj h := by linarith
    have hcst : K ≤ T.dmin / 32 / Ψ t η ^ 3 := by
      rw [div_div]
      apply div_le_div_of_nonneg_left (degree_nonneg T) (by change 0 < 32 * Real.sqrt (W t η) ^ 3; positivity)
      exact drift_constant (W tj h) (W t η) hv hw hW
    have hcn : 0 ≤ C t η := Nat.cast_nonneg _
    have hlocal := lemma_3_5 T σ₀ t η hH hs
    change (∫ ω, Ψ (t + 1) ω ∂ R) ≤
      Ψ t η - T.dmin / 32 * (C t η / Ψ t η ^ 3) at hlocal
    have hmul := mul_le_mul_of_nonneg_right hcst hcn
    have heq : T.dmin / 32 / Ψ t η ^ 3 * C t η = T.dmin / 32 * (C t η / Ψ t η ^ 3) := by ring
    rw [heq] at hmul
    change (∫ ω, (Ψ (t + 1) ω - Ψ t ω) ∂ R) ≤ ∫ ω, g t ω ∂ R
    rw [integral_sub (hΨ R _) (hΨ R _), hcur, hcut]
    linarith
  have hsum (Q : ℕ → (ℕ → V → Fin 2) → ℝ) (hQ : ∀ t, Integrable (Q t) P) :
      (∫ ω, (∑ t ∈ Finset.Ico tj M, (A t).indicator (Q t) ω) ∂P.restrict E) =
        ∑ t ∈ Finset.Ico tj M, ∫ ω in A t, Q t ω ∂P := by
    rw [integral_finsetSum _ (fun t ht => ((hQ t).indicator (hA t (Finset.mem_Ico.mp ht).1)).integrableOn)]
    apply Finset.sum_congr rfl
    intro t ht
    rw [integral_indicator (hA t (Finset.mem_Ico.mp ht).1), Measure.restrict_restrict_of_subset]
    exact fun _ hω => hω.1
  have htrim (Q : ℕ → (ℕ → V → Fin 2) → ℝ) (ω : ℕ → V → Fin 2) (hω : ω ∈ E) :
      (∑ t ∈ Finset.Ico tj M, (A t).indicator (Q t) ω) =
        ∑ t ∈ Finset.Ico tj (τ ω), Q t ω := by
    have hle : τ ω ≤ M := stop_cap T Δ j ω
    have hsub : Finset.Ico tj (τ ω) ⊆ Finset.Ico tj M := by
      intro t ht
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp ht).1, (Finset.mem_Ico.mp ht).2.trans_le hle⟩
    calc
      _ = ∑ t ∈ Finset.Ico tj (τ ω), (A t).indicator (Q t) ω := by
        symm
        apply Finset.sum_subset hsub
        intro t ht ht'
        refine Set.indicator_of_notMem (s := A t) (fun hat => ht' ?_) _
        exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp ht).1, hat.2⟩
      _ = _ := Finset.sum_congr rfl fun t ht =>
        Set.indicator_of_mem (show ω ∈ A t from ⟨hω, (Finset.mem_Ico.mp ht).2⟩) _
  have hfEq (ω : ℕ → V → Fin 2) (hω : ω ∈ E) :
      (∑ t ∈ Finset.Ico tj M, (A t).indicator (f t) ω) = Ψ (τ ω) ω - Ψ tj h := by
    rw [htrim f ω hω, telescoping (fun t => Ψ t ω) tj (τ ω) (hτlo ω hω)]
    exact congrArg (fun y => Ψ (τ ω) ω - psi T (minoritySet T y)) (hω.2 tj le_rfl)
  have hgEq (ω : ℕ → V → Fin 2) (hω : ω ∈ E) :
      (∑ t ∈ Finset.Ico tj M, (A t).indicator (g t) ω) =
        -K * ∑ t ∈ Finset.Ico tj (τ ω), C t ω := by
    rw [htrim g ω hω, Finset.mul_sum]
  have haele := ae_restrict_mem (μ := P) hE
  have hwhole :
      (∫ ω, (Ψ (τ ω) ω - Ψ tj h) ∂P.restrict E) ≤
        ∫ ω, (-K * ∑ t ∈ Finset.Ico tj (τ ω), C t ω) ∂P.restrict E := by
    rw [← integral_congr_ae (haele.mono hfEq), ← integral_congr_ae (haele.mono hgEq), hsum f hf, hsum g hg]
    exact Finset.sum_le_sum fun t ht => hstep t (Finset.mem_Ico.mp ht).1
  change (∫ ω, (Ψ (τ ω) ω - Ψ tj h) ∂P[|E]) ≤
      -K * ∫ ω, (∑ t ∈ Finset.Ico tj (τ ω), C t ω) ∂P[|E]
  rw [← integral_const_mul]
  simp only [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hwhole ENNReal.toReal_nonneg

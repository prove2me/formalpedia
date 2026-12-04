-- Prove2me | solution 1 for TemporalVoter.corollary_3_11
-- status  : ACCEPTED   (prove)
-- author  : @holgerdell
-- created : 2026-12-04T09:52:20.498643+00:00
-- url     : https://prove2.me/submissions/275bbff5-c61e-41a0-bbb3-761d65bca2c6

import Theorems.hex_d9.hex_2c.Thm_TemporalVoter_corollary_2_7
import Theorems.hex_10.hex_a3.Thm_TemporalVoter_lemma_3_9
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Tactic.NormNum
import Definitions.hex_bd.hex_dd.Def_TemporalVoter_minoritySet
import Mathlib.Probability.Process.Stopping
import Mathlib.Tactic.Linarith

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

private theorem log_drift_pair {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : Ω → ℝ) (hY : Integrable Y P) (hYmeas : StronglyMeasurable Y)
    (hY_nat : ∀ ω, ∃ n : ℕ, Y ω = n) (x : ℝ) (hx : ∃ n : ℕ, x = n)
    (hmean : (∫ ω, Y ω ∂P) ≤ x) (ξ : ℝ) (hξ : 0 ≤ ξ)
    (hdev : ξ * x ≤ ∫ ω, |Y ω - x| ∂P) :
    ∫ ω, (Real.log (1 + Y ω) - Real.log (1 + x)) ∂P ≤
      -(if 0 < x then ξ ^ 2 / 96 else 0) := by
  let ℱ : Filtration ℕ m :=
    { seq := fun n => if n = 0 then ⊥ else m
      mono' := by
        intro i j hij
        by_cases hi : i = 0
        · simp [hi]
        · have hj : j ≠ 0 := by omega
          simp [hi, hj]
      le' := by intro n; split <;> simp }
  let X (t : ℕ) (ω : Ω) : ℝ := if t = 0 then x else Y ω
  have hX : Supermartingale X ℱ P := by
    apply supermartingale_of_setIntegral_succ_le
    · intro t
      by_cases ht : t = 0
      · simp [X, ht, stronglyMeasurable_const]
      · change StronglyMeasurable[if t = 0 then ⊥ else m] (X t)
        rw [if_neg ht]
        simpa [X, ht] using hYmeas
    · intro t
      by_cases ht : t = 0
      · simpa [X, ht] using (integrable_const x : Integrable (fun _ : Ω => x) P)
      · simpa [X, ht] using hY
    · intro i s hs
      by_cases hi : i = 0
      · subst i
        have hs' : MeasurableSet[⊥] s := by simpa [ℱ] using hs
        rcases MeasurableSpace.measurableSet_bot_iff.mp hs' with rfl | rfl
        · simp
        · simpa [X] using hmean
      · simp [X, hi]
  have hX_nat (t : ℕ) (ω : Ω) : ∃ n : ℕ, X t ω = n := by
    by_cases ht : t = 0
    · simpa [X, ht] using hx
    · simpa [X, ht] using hY_nat ω
  simpa [X] using lemma_3_9 P ℱ X hX hX_nat 0 Set.univ MeasurableSet.univ
    (by simp) x (by simp [X]) ξ hξ (by simpa [X] using hdev)

private theorem vol_nat {V : Type} [Fintype V] (T : TemporalGraph V) (S : Finset V) :
    ∃ n : ℕ, T.vol S = n :=
  ⟨∑ v ∈ S, T.d v, (Nat.cast_sum _ _).symm⟩

open TemporalVoter in
theorem solution {V : Type} [Fintype V] (T : TemporalGraph V) (σ₀ : V → Fin 2)
    (Δ : ℕ → ℕ) (_hΔ : ∀ j, 1 ≤ Δ j) (j tj : ℕ) (h : ℕ → V → Fin 2)
    (hpos : 0 < voterLaw T 2 σ₀ (stoppedHistoryEvent T Δ j tj h)) :
    ∫ ω, (chi T (minoritySet T (ω (stoppingTimes T Δ (j + 1) ω))) - chi T (minoritySet T (h tj)))
        ∂(voterLaw T 2 σ₀)[|stoppedHistoryEvent T Δ j tj h] ≤ 0 ∧
      (minoritySet T (h tj) ≠ ∅ → ¬ IsStable T σ₀ Δ j tj h →
        ∫ ω, (chi T (minoritySet T (ω (stoppingTimes T Δ (j + 1) ω))) - chi T (minoritySet T (h tj)))
          ∂(voterLaw T 2 σ₀)[|stoppedHistoryEvent T Δ j tj h] ≤ -(1 / 10000 : ℝ)) := by
  let P := voterLaw T 2 σ₀
  let E := stoppedHistoryEvent T Δ j tj h
  let ν := P[|E]
  let ℱ := Filtration.piLE (X := fun _ : ℕ => V → Fin 2)
  let X (n : ℕ) (ω : ℕ → V → Fin 2) := T.vol (minoritySet T (ω n))
  let τ (ω : ℕ → V → Fin 2) : WithTop ℕ := stoppingTimes T Δ (j + 1) ω
  let M := max tj (Iplus Δ j + 1)
  let Y (ω : ℕ → V → Fin 2) := X (stoppingTimes T Δ (j + 1) ω) ω
  let x := T.vol (minoritySet T (h tj))
  have : IsProbabilityMeasure P := by unfold P voterLaw; infer_instance
  have : IsProbabilityMeasure ν := cond_isProbabilityMeasure hpos.ne'
  have hs : Supermartingale X ℱ P := corollary_2_7 T σ₀
  have hτ : IsStoppingTime ℱ τ := stop_isStoppingTime T Δ (j + 1)
  have hE : MeasurableSet[ℱ tj] E := stoppedHistory_measurable T Δ j tj h
  have hstop : Supermartingale (stoppedProcess X τ) ℱ P := by
    have H := (hs.neg.stoppedProcess hτ).neg
    have he : stoppedProcess (-X) τ = -(stoppedProcess X τ) := rfl
    simpa only [he, neg_neg] using H
  have hYM (ω : ℕ → V → Fin 2) : stoppedProcess X τ M ω = Y ω := by
    have hle : τ ω ≤ (M : WithTop ℕ) := WithTop.coe_le_coe.mpr
      ((stop_cap T Δ j ω).trans (le_max_right tj (Iplus Δ j + 1)))
    exact stoppedProcess_eq_of_ge (u := X) (i := M) hle
  have htE (ω : ℕ → V → Fin 2) (hω : ω ∈ E) : stoppedProcess X τ tj ω = x := by
    have hle := stop_mono_succ T Δ j ω
    have ht : tj ≤ stoppingTimes T Δ (j + 1) ω := hω.1 ▸ hle
    have hle' : (tj : WithTop ℕ) ≤ τ ω := WithTop.coe_le_coe.mpr ht
    rw [stoppedProcess_eq_of_le (u := X) (i := tj) hle']
    change T.vol (minoritySet T (ω tj)) = x
    rw [hω.2 tj le_rfl]
  have hY : Integrable Y P := (hstop.integrable M).congr (ae_of_all _ hYM)
  have hYmeas : StronglyMeasurable Y := by
    have he : stoppedProcess X τ M = Y := funext hYM
    rw [← he]
    exact (hstop.stronglyAdapted M).mono (ℱ.le M)
  have hYν : Integrable Y ν :=
    hY.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hpos.ne')
  have hmean : (∫ ω, Y ω ∂ν) ≤ x := by
    have hE_top : MeasurableSet E := ℱ.le tj E hE
    have hStopped := hstop.setIntegral_le (le_max_left tj (Iplus Δ j + 1)) hE
    simp only [ν, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul]
    rw [← integral_congr_ae (ae_of_all _ hYM : stoppedProcess X τ M =ᵐ[P.restrict E] Y)]
    refine (mul_le_mul_of_nonneg_left hStopped ENNReal.toReal_nonneg).trans ?_
    rw [setIntegral_congr_fun hE_top htE, setIntegral_const, smul_eq_mul, measureReal_def]
    have he : (P E)⁻¹ * P E = 1 := ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top P E)
    have he' : ((P E)⁻¹).toReal * (P E).toReal = 1 := by
      rw [← ENNReal.toReal_mul, he, ENNReal.toReal_one]
    rw [← mul_assoc, he', one_mul]
  change (∫ ω, (Real.log (1 + Y ω) - Real.log (1 + x)) ∂ν ≤ 0) ∧ _
  have hpair := log_drift_pair ν Y hYν hYmeas (fun _ => vol_nat T _) x (vol_nat T _) hmean
  have hzero : (0 : ℝ) * x ≤ ∫ ω, |Y ω - x| ∂ν :=
    by simpa using (integral_nonneg (μ := ν) (fun ω => abs_nonneg (Y ω - x)))
  refine ⟨by simpa using hpair 0 le_rfl hzero, ?_⟩
  intro hs0 hunstable
  have hdev : (1 / 8 : ℝ) * x ≤ ∫ ω, |Y ω - x| ∂ν := by
    simpa [div_eq_mul_inv, mul_comm] using le_of_not_gt hunstable
  have hx_pos : 0 < x := by
    obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hs0
    exact (by exact_mod_cast T.one_le_d v : (0 : ℝ) < T.d v).trans_le
      (Finset.single_le_sum (fun _ _ => Nat.cast_nonneg _) hv)
  refine (hpair (1 / 8) (by norm_num) hdev).trans ?_
  rw [if_pos hx_pos]
  norm_num

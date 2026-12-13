-- Prove2me | solution 1 for PerishableInventory.marks_procedure_draws
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-12-13T18:53:04.500467+00:00
-- url     : https://prove2.me/submissions/6273f048-c215-4be8-97f4-cbe5c31f0bfb

import Mathlib
import Definitions.hex_52.hex_03.Def_perishable_inventory_marks

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open PerishableInventory

/-! Proof of `marks_procedure_draws`. The position of the next unused draw evolves on its own as
`k ↦ k + N(k)`, where `N(k)` is the length of the clearing cycle from `k`. For `B ∈ 𝓕_k` the
single-step independence gives `P(B ∩ {D_k < z, …, D_{k+M-1} < z}) = P(B) F(z-)^M`, so a tail
sum gives `E[N(k); B] ≤ P(B) / α` with `α = μ [z, ∞)`. Splitting on `{N(k) = N} ∈ 𝓕_{k+N}` and
inducting on the number of cycles gives `E[k_n; B] ≤ (k + n / α) P(B)`. -/

/-- A clearing cycle has length `0` exactly when no draw from `k` on reaches `z`. -/
theorem mpd_CL_eq_zero_iff (ξ : ℕ → ℝ) (z : ℝ) (k : ℕ) :
    clearingLength ξ z k = 0 ↔ ∀ i, ξ (k + i) < z := by
  unfold clearingLength
  rw [Nat.sInf_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h.1 (by norm_num)
    · intro i
      by_contra hc
      have hmem : i + 1 ∈ {N : ℕ | 1 ≤ N ∧ z ≤ ξ (k + N - 1)} :=
        ⟨by omega, by rw [show k + (i + 1) - 1 = k + i by omega]; exact not_lt.1 hc⟩
      rw [h] at hmem
      exact hmem
  · intro h
    right
    ext N
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
    intro hN
    have := h (N - 1)
    rwa [show k + (N - 1) = k + N - 1 by omega] at this

/-- A clearing cycle has length `M + 1` exactly when draw `k + M` is the first one from `k` on
that reaches `z`. -/
theorem mpd_CL_eq_succ_iff (ξ : ℕ → ℝ) (z : ℝ) (k M : ℕ) :
    clearingLength ξ z k = M + 1 ↔ z ≤ ξ (k + M) ∧ ∀ i < M, ξ (k + i) < z := by
  unfold clearingLength
  constructor
  · intro h
    have hne : {N : ℕ | 1 ≤ N ∧ z ≤ ξ (k + N - 1)}.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, Nat.sInf_empty] at h
      omega
    have hmem := Nat.sInf_mem hne
    rw [h] at hmem
    refine ⟨by simpa using hmem.2, fun i hi => ?_⟩
    have hnot : i + 1 ∉ {N : ℕ | 1 ≤ N ∧ z ≤ ξ (k + N - 1)} :=
      Nat.notMem_of_lt_sInf (by omega)
    by_contra hc
    exact hnot ⟨by omega, by rw [show k + (i + 1) - 1 = k + i by omega]; exact not_lt.1 hc⟩
  · rintro ⟨h1, h2⟩
    have hmem : M + 1 ∈ {N : ℕ | 1 ≤ N ∧ z ≤ ξ (k + N - 1)} := ⟨by omega, by simpa using h1⟩
    apply le_antisymm (Nat.sInf_le hmem)
    apply le_csInf ⟨_, hmem⟩
    intro N hN
    by_contra hc
    have hN1 : 1 ≤ N := hN.1
    have h3 := hN.2
    rw [show k + N - 1 = k + (N - 1) by omega] at h3
    have := h2 (N - 1) (by omega)
    linarith

/-- Before the end of a clearing cycle every draw is below `z`. -/
theorem mpd_lt_CL (ξ : ℕ → ℝ) (z : ℝ) (k M : ℕ) (hM : M < clearingLength ξ z k) :
    ∀ i < M, ξ (k + i) < z := by
  have hne : clearingLength ξ z k ≠ 0 := by omega
  obtain ⟨L, hL⟩ : ∃ L, clearingLength ξ z k = L + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_ne_zero hne).symm⟩
  have := ((mpd_CL_eq_succ_iff ξ z k L).1 hL).2
  intro i hi
  exact this i (by omega)

/-- One step of the position process: `k ↦ k + N(k)`. -/
noncomputable def mpd_next (ξ : ℕ → ℝ) (z : ℝ) (k : ℕ) : ℕ := k + clearingLength ξ z k

/-- The position after `j` iterations is the `j`-th iterate of `mpd_next` from `0`. -/
theorem mpd_markState_snd (m : ℕ) (h p w ℓ z η : ℝ) (ξ : ℕ → ℝ) (j : ℕ) :
    (markState m h p w ℓ z η ξ j).2 = (mpd_next ξ z)^[j] 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

section
variable {μ : Measure ℝ} (S : DemandEnv μ)

/-- The event that the clearing cycle starting at `k` has length `N`. -/
def mpd_cycleEvent (z : ℝ) (k N : ℕ) : Set S.Ω :=
  {ω | clearingLength (fun i => S.D i ω) z k = N}

/-- Each demand is measurable for the ambient σ-algebra. -/
theorem mpd_D_meas (t : ℕ) : Measurable (S.D t) :=
  (S.meas t).mono (S.𝓕.le (t + 1)) le_rfl

/-- `{D_k < z, …, D_{k+M-1} < z} ∈ 𝓕_{k+M}`. -/
theorem mpd_A_meas (z : ℝ) (k M : ℕ) :
    MeasurableSet[S.𝓕 (k + M)] {ω | ∀ i < M, S.D (k + i) ω < z} := by
  have hset : {ω | ∀ i < M, S.D (k + i) ω < z} =
      ⋂ i ∈ Finset.range M, S.D (k + i) ⁻¹' Set.Iio z := by
    ext ω; simp
  rw [hset]
  refine Finset.measurableSet_biInter _ (fun i hi => ?_)
  have hi' : i < M := Finset.mem_range.1 hi
  exact S.𝓕.mono (by omega) _ ((S.meas (k + i)) measurableSet_Iio)

/-- `{N(k) = M + 1} ∈ 𝓕_{k+M+1}`. -/
theorem mpd_E_succ_meas (z : ℝ) (k M : ℕ) :
    MeasurableSet[S.𝓕 (k + (M + 1))] (mpd_cycleEvent S z k (M + 1)) := by
  have hset : mpd_cycleEvent S z k (M + 1) =
      (S.D (k + M) ⁻¹' Set.Ici z) ∩ {ω | ∀ i < M, S.D (k + i) ω < z} := by
    ext ω
    simp only [mpd_cycleEvent, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_Ici]
    exact mpd_CL_eq_succ_iff _ z k M
  rw [hset]
  refine MeasurableSet.inter ?_ ?_
  · exact S.𝓕.mono (by omega) _ ((S.meas (k + M)) measurableSet_Ici)
  · exact S.𝓕.mono (by omega) _ (mpd_A_meas S z k M)

/-- `{N(k) = N}` is measurable. -/
theorem mpd_E_meas (z : ℝ) (k N : ℕ) : MeasurableSet (mpd_cycleEvent S z k N) := by
  cases N with
  | zero =>
    have hset : mpd_cycleEvent S z k 0 = ⋂ i, S.D (k + i) ⁻¹' Set.Iio z := by
      ext ω
      simp only [mpd_cycleEvent, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Iio]
      exact mpd_CL_eq_zero_iff _ z k
    rw [hset]
    exact MeasurableSet.iInter (fun i => mpd_D_meas S (k + i) measurableSet_Iio)
  | succ M => exact S.𝓕.le (k + (M + 1)) _ (mpd_E_succ_meas S z k M)

/-- `P(B ∩ {D_k < z, …, D_{k+M-1} < z}) = P(B) F(z-)^M` for `B ∈ 𝓕_k`. -/
theorem mpd_indep_A (z : ℝ) (k : ℕ) (B : Set S.Ω) (hB : MeasurableSet[S.𝓕 k] B) (M : ℕ) :
    S.P (B ∩ {ω | ∀ i < M, S.D (k + i) ω < z}) = S.P B * μ (Set.Iio z) ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hset : B ∩ {ω | ∀ i < M + 1, S.D (k + i) ω < z} =
        (S.D (k + M) ⁻¹' Set.Iio z) ∩ (B ∩ {ω | ∀ i < M, S.D (k + i) ω < z}) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio]
      constructor
      · rintro ⟨hb, h⟩
        exact ⟨h M (by omega), hb, fun i hi => h i (by omega)⟩
      · rintro ⟨h1, hb, h⟩
        refine ⟨hb, fun i hi => ?_⟩
        by_cases hiM : i < M
        · exact h i hiM
        · have hiM' : i = M := by omega
          subst hiM'
          exact h1
    have hBA : MeasurableSet[S.𝓕 (k + M)] (B ∩ {ω | ∀ i < M, S.D (k + i) ω < z}) :=
      (S.𝓕.mono (by omega) _ hB).inter (mpd_A_meas S z k M)
    have hD : MeasurableSet[MeasurableSpace.comap (S.D (k + M)) inferInstance]
        (S.D (k + M) ⁻¹' Set.Iio z) := ⟨Set.Iio z, measurableSet_Iio, rfl⟩
    have hlaw : S.P (S.D (k + M) ⁻¹' Set.Iio z) = μ (Set.Iio z) := by
      rw [← Measure.map_apply (mpd_D_meas S (k + M)) measurableSet_Iio, S.law]
    rw [hset, (Indep_iff _ _ _).1 (S.indep (k + M)) _ _ hD hBA, ih, hlaw, pow_succ]
    ring

/-- Tail-sum bound: `E[N(k); B] ≤ P(B) / (1 - F(z-))` for `B ∈ 𝓕_k`. -/
theorem mpd_CL_tail (z : ℝ) (k : ℕ) (B : Set S.Ω) (hB : MeasurableSet[S.𝓕 k] B) :
    ∫⁻ ω in B, (clearingLength (fun i => S.D i ω) z k : ℝ≥0∞) ∂S.P
      ≤ S.P B * (1 - μ (Set.Iio z))⁻¹ := by
  have hAm : ∀ M, MeasurableSet {ω | ∀ i < M, S.D (k + i) ω < z} :=
    fun M => S.𝓕.le (k + M) _ (mpd_A_meas S z k M)
  have hpt : ∀ ω, (clearingLength (fun i => S.D i ω) z k : ℝ≥0∞)
      ≤ ∑' M : ℕ, {ω | ∀ i < M, S.D (k + i) ω < z}.indicator 1 ω := by
    intro ω
    calc (clearingLength (fun i => S.D i ω) z k : ℝ≥0∞)
        = ∑ M ∈ Finset.range (clearingLength (fun i => S.D i ω) z k), (1 : ℝ≥0∞) := by simp
      _ = ∑ M ∈ Finset.range (clearingLength (fun i => S.D i ω) z k),
            {ω | ∀ i < M, S.D (k + i) ω < z}.indicator 1 ω := by
          refine Finset.sum_congr rfl (fun M hM => ?_)
          rw [Set.indicator_of_mem]
          · rfl
          · exact mpd_lt_CL (fun i => S.D i ω) z k M (Finset.mem_range.1 hM)
      _ ≤ ∑' M : ℕ, {ω | ∀ i < M, S.D (k + i) ω < z}.indicator 1 ω := ENNReal.sum_le_tsum _
  calc ∫⁻ ω in B, (clearingLength (fun i => S.D i ω) z k : ℝ≥0∞) ∂S.P
      ≤ ∫⁻ ω in B, ∑' M : ℕ, {ω | ∀ i < M, S.D (k + i) ω < z}.indicator 1 ω ∂S.P :=
        lintegral_mono hpt
    _ = ∑' M : ℕ, ∫⁻ ω in B, {ω | ∀ i < M, S.D (k + i) ω < z}.indicator 1 ω ∂S.P :=
        lintegral_tsum (fun M => (measurable_const.indicator (hAm M)).aemeasurable)
    _ = ∑' M : ℕ, S.P B * μ (Set.Iio z) ^ M := by
        congr 1
        ext M
        rw [lintegral_indicator_one (hAm M), Measure.restrict_apply (hAm M), Set.inter_comm,
          mpd_indep_A S z k B hB M]
    _ = S.P B * (1 - μ (Set.Iio z))⁻¹ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]


/-- Main bound: for `B ∈ 𝓕_k`, `E[k_n; B] ≤ (k + n c) P(B)` where `k_n` is the position after
`n` cycles from `k` and `c = (1 - F(z-))⁻¹`. -/
theorem mpd_main (z : ℝ) (n : ℕ) : ∀ (k : ℕ) (B : Set S.Ω), MeasurableSet[S.𝓕 k] B →
    ∫⁻ ω in B, (((mpd_next (fun i => S.D i ω) z)^[n] k : ℕ) : ℝ≥0∞) ∂S.P
      ≤ ((k : ℝ≥0∞) + n * (1 - μ (Set.Iio z))⁻¹) * S.P B := by
  induction n with
  | zero =>
    intro k B hB
    simp only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_mul, add_zero]
    rw [setLIntegral_const]
  | succ n ih =>
    intro k B hB
    have hBm : MeasurableSet B := S.𝓕.le k _ hB
    have hBE : ∀ N, MeasurableSet (B ∩ mpd_cycleEvent S z k N) :=
      fun N => hBm.inter (mpd_E_meas S z k N)
    have hdisj : Pairwise (Function.onFun Disjoint fun N => B ∩ mpd_cycleEvent S z k N) := by
      intro N N' hNN'
      refine Set.disjoint_left.2 (fun ω h1 h2 => hNN' ?_)
      exact h1.2.symm.trans h2.2
    have hU : ⋃ N, B ∩ mpd_cycleEvent S z k N = B := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun ⟨_, hb, _⟩ => hb, fun hb => ⟨_, hb, rfl⟩⟩
    have hdec : ∀ g : S.Ω → ℝ≥0∞,
        ∫⁻ ω in B, g ω ∂S.P = ∑' N, ∫⁻ ω in B ∩ mpd_cycleEvent S z k N, g ω ∂S.P := by
      intro g
      rw [← lintegral_iUnion hBE hdisj, hU]
    have hpiece : ∀ N, ∫⁻ ω in B ∩ mpd_cycleEvent S z k N,
        (((mpd_next (fun i => S.D i ω) z)^[n + 1] k : ℕ) : ℝ≥0∞) ∂S.P
        ≤ ∫⁻ ω in B ∩ mpd_cycleEvent S z k N, ((k : ℝ≥0∞) + n * (1 - μ (Set.Iio z))⁻¹
            + clearingLength (fun i => S.D i ω) z k) ∂S.P := by
      intro N
      have hR : ∫⁻ ω in B ∩ mpd_cycleEvent S z k N, ((k : ℝ≥0∞) + n * (1 - μ (Set.Iio z))⁻¹
            + clearingLength (fun i => S.D i ω) z k) ∂S.P
          = ((k : ℝ≥0∞) + n * (1 - μ (Set.Iio z))⁻¹ + N) * S.P (B ∩ mpd_cycleEvent S z k N) := by
        rw [← setLIntegral_const]
        refine setLIntegral_congr_fun (hBE N) (fun ω hω => ?_)
        rw [show clearingLength (fun i => S.D i ω) z k = N from hω.2]
      rw [hR]
      cases N with
      | zero =>
        have hfix : Set.EqOn (fun ω => (((mpd_next (fun i => S.D i ω) z)^[n + 1] k : ℕ) : ℝ≥0∞))
            (fun _ => (k : ℝ≥0∞)) (B ∩ mpd_cycleEvent S z k 0) := by
          intro ω hω
          have h0 : mpd_next (fun i => S.D i ω) z k = k := by
            rw [mpd_next, show clearingLength (fun i => S.D i ω) z k = 0 from hω.2, add_zero]
          simp only
          rw [Function.iterate_fixed h0]
        rw [setLIntegral_congr_fun (hBE 0) hfix, setLIntegral_const]
        gcongr
        simp only [Nat.cast_zero, add_zero]
        exact le_self_add
      | succ M =>
        have hstep : Set.EqOn (fun ω => (((mpd_next (fun i => S.D i ω) z)^[n + 1] k : ℕ) : ℝ≥0∞))
            (fun ω => (((mpd_next (fun i => S.D i ω) z)^[n] (k + (M + 1)) : ℕ) : ℝ≥0∞))
            (B ∩ mpd_cycleEvent S z k (M + 1)) := by
          intro ω hω
          have h1 : mpd_next (fun i => S.D i ω) z k = k + (M + 1) := by
            rw [mpd_next, show clearingLength (fun i => S.D i ω) z k = M + 1 from hω.2]
          simp only
          rw [Function.iterate_succ_apply, h1]
        rw [setLIntegral_congr_fun (hBE _) hstep]
        have hmeas : MeasurableSet[S.𝓕 (k + (M + 1))] (B ∩ mpd_cycleEvent S z k (M + 1)) :=
          (S.𝓕.mono (by omega) _ hB).inter (mpd_E_succ_meas S z k M)
        calc _ ≤ (((k + (M + 1) : ℕ) : ℝ≥0∞) + n * (1 - μ (Set.Iio z))⁻¹)
              * S.P (B ∩ mpd_cycleEvent S z k (M + 1)) := ih (k + (M + 1)) _ hmeas
          _ = ((k : ℝ≥0∞) + n * (1 - μ (Set.Iio z))⁻¹ + ((M + 1 : ℕ) : ℝ≥0∞))
              * S.P (B ∩ mpd_cycleEvent S z k (M + 1)) := by push_cast; ring
    calc ∫⁻ ω in B, (((mpd_next (fun i => S.D i ω) z)^[n + 1] k : ℕ) : ℝ≥0∞) ∂S.P
        = ∑' N, ∫⁻ ω in B ∩ mpd_cycleEvent S z k N,
            (((mpd_next (fun i => S.D i ω) z)^[n + 1] k : ℕ) : ℝ≥0∞) ∂S.P := hdec _
      _ ≤ ∑' N, ∫⁻ ω in B ∩ mpd_cycleEvent S z k N, ((k : ℝ≥0∞) + n * (1 - μ (Set.Iio z))⁻¹
            + clearingLength (fun i => S.D i ω) z k) ∂S.P := ENNReal.tsum_le_tsum hpiece
      _ = ∫⁻ ω in B, ((k : ℝ≥0∞) + n * (1 - μ (Set.Iio z))⁻¹
            + clearingLength (fun i => S.D i ω) z k) ∂S.P := (hdec _).symm
      _ = ((k : ℝ≥0∞) + n * (1 - μ (Set.Iio z))⁻¹) * S.P B
            + ∫⁻ ω in B, (clearingLength (fun i => S.D i ω) z k : ℝ≥0∞) ∂S.P := by
          rw [lintegral_add_left measurable_const, setLIntegral_const]
      _ ≤ ((k : ℝ≥0∞) + n * (1 - μ (Set.Iio z))⁻¹) * S.P B
            + S.P B * (1 - μ (Set.Iio z))⁻¹ := by
          gcongr
          exact mpd_CL_tail S z k B hB
      _ = ((k : ℝ≥0∞) + ((n + 1 : ℕ) : ℝ≥0∞) * (1 - μ (Set.Iio z))⁻¹) * S.P B := by
          push_cast; ring

end

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ)
    (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (S : DemandEnv μ) :
    ∫⁻ ω, (markDraws μ m h p w x (fun i => S.D i ω) : ℝ≥0∞) ∂S.P
      ≤ (markIterations h p w x : ℝ≥0∞) / μ (Set.Ici (nvTarget μ h p)) := by
  have hα : 1 - μ (Set.Iio (nvTarget μ h p)) = μ (Set.Ici (nvTarget μ h p)) := by
    rw [← Set.compl_Ici, prob_compl_eq_one_sub measurableSet_Ici,
      ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
  unfold markDraws
  split_ifs with hle
  · simp
  · simp only [mpd_markState_snd]
    have hmain := mpd_main S (nvTarget μ h p) (markIterations h p w x) 0 Set.univ
      MeasurableSet.univ
    simp only [Measure.restrict_univ, measure_univ, mul_one, Nat.cast_zero, zero_add] at hmain
    rw [hα, ← div_eq_mul_inv] at hmain
    exact hmain

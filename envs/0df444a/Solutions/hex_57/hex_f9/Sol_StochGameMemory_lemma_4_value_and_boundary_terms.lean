-- Prove2me | solution 1 for StochGameMemory.lemma_4_value_and_boundary_terms
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:56:29.212971+00:00
-- url     : https://prove2.me/submissions/c622e674-e206-48c6-9734-eb5c6e125511

import Mathlib
import Theorems.hex_72.hex_e3.Thm_StochGameMemory_general_payoff_bound
import Theorems.hex_4e.hex_de.Thm_StochGameMemory_discValue_spec
import Theorems.hex_be.hex_4f.Thm_StochGameMemory_discValue_holder_at_zero
import Theorems.hex_20.hex_2a.Thm_StochGameMemory_lamLog_value_conditions


open MeasureTheory ProbabilityTheory Finset StochGameMemory
theorem solution
    {Z I J : Type*} [Fintype Z] [Fintype I] [Fintype J] [Nonempty Z] [Nonempty I] [Nonempty J]
    (Γ : StochasticGame Z I J) (hr : ∀ z a b, 0 ≤ Γ.r z a b ∧ Γ.r z a b ≤ 1)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ < M →
      ∀ (x : ℝ → Z → PMF I), (∀ lam : ℝ, 0 < lam → lam < 1 → Γ.IsDiscOptimalStationary lam (x lam)) →
      ∀ (τ : P2Strategy Z ℕ I J) (z₁ : Z) (n : ℕ), 1 ≤ n →
        Γ.limValue z₁ - ε / 8 ≤
            ∫ ω, (1 / (n : ℝ)) * ∑ i ∈ Icc 1 n,
                Γ.discValue (lamLog (sOf ε M (memAt ω (i + 1)))) (stateAt ω (i + 1))
              ∂(Γ.sec4Measure ε M lamLog (StochasticGame.sec4Act ε M lamLog x) τ z₁) ∧
        -9 / (n * ε * lamLog M) ≤
            -∫ ω, (1 / (n : ℝ)) * ∑ i ∈ Icc 1 n,
                (if sOf ε M (memAt ω i) = M then (1 : ℝ) else 0)
              ∂(Γ.sec4Measure ε M lamLog (StochasticGame.sec4Act ε M lamLog x) τ z₁) ∧
        (72 / (ε ^ 2 * lamLog M) ≤ n → -(ε / 8) ≤ -9 / (n * ε * lamLog M)) := by
  have hv01 : ∀ lam : ℝ, 0 < lam → lam < 1 → ∀ z,
      0 ≤ Γ.discValue lam z ∧ Γ.discValue lam z ≤ 1 := by
    intro lam h0 h1 z
    have hs := discValue_spec Γ lam h0 h1.le
    exact ⟨hs.2.2.2.1 0 (fun z a b => (hr z a b).1) z, hs.2.2.2.2 1 (fun z a b => (hr z a b).2) z⟩
  obtain ⟨β, C, lam₁, hβ, hC, hlam₁, hhold⟩ := discValue_holder_at_zero Γ
  obtain ⟨M₁, hM₁, hM₁'⟩ := lamLog_value_conditions Γ.discValue Γ.limValue β C lam₁ hβ hC hlam₁
    hhold ε hε0 hε1
  obtain ⟨M₂, hM₂, hM₂'⟩ := general_payoff_bound Γ hr hv01 ε hε0 hε1
  refine ⟨max (max M₁ M₂) (Real.exp (8 / ε)), ?_⟩
  intro M hM x hx τ z₁ n hn
  have hMM₁ : M₁ ≤ M := by
    have := le_max_left M₁ M₂; have := le_max_left (max M₁ M₂) (Real.exp (8 / ε)); linarith
  have hMM₂ : M₂ ≤ M := by
    have := le_max_right M₁ M₂; have := le_max_left (max M₁ M₂) (Real.exp (8 / ε)); linarith
  have hMe : Real.exp (8 / ε) ≤ M := by
    have := le_max_right (max M₁ M₂) (Real.exp (8 / ε)); linarith
  have hMpos : 0 < M := (Real.exp_pos _).trans_le hMe
  have hlogM : 8 / ε ≤ Real.log M := by rwa [Real.le_log_iff_exp_le hMpos]
  have hlogMpos : 0 < Real.log M := lt_of_lt_of_le (by positivity) hlogM
  have hphi : 1 / Real.log M ≤ ε / 8 := by
    rw [div_le_iff₀ hlogMpos]
    have := mul_le_mul_of_nonneg_left hlogM (show 0 ≤ ε / 8 by positivity)
    rw [show ε / 8 * (8 / ε) = 1 by field_simp] at this
    linarith
  obtain ⟨hV1, hVz⟩ := hM₁' M hMM₁
  set V : Z → ℝ := fun z => max (Γ.limValue z) 0 with hVdef
  have hV0 : ∀ z, 0 ≤ V z := fun z => le_max_right _ _
  have hVz' : ∀ z, V z - ε / 8 ≤ Γ.discValue (lamLog M) z - 1 / Real.log M := by
    intro z
    have hlamM : 0 < lamLog M := by
      unfold lamLog; positivity
    have hlamM1 : lamLog M < 1 := by
      unfold lamLog
      have h9 : 2 ≤ Real.log M := by
        have : (2 : ℝ) ≤ 8 / ε := by rw [le_div_iff₀ hε0]; linarith
        linarith
      have hM1 : 1 ≤ M := by
        have := Real.add_one_le_exp (8 / ε)
        have : (0 : ℝ) ≤ 8 / ε := by positivity
        linarith
      rw [div_lt_one (by positivity)]
      nlinarith
    have := (hv01 _ hlamM hlamM1 z).1
    simp only [hVdef]
    rcases le_total (Γ.limValue z) 0 with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; exact hVz z
  have hupd : Γ.sec4Update ε M lamLog =
      Γ.encUpdate ε M lamLog id (fun k _ => k) (fun z _ a b => Γ.r z a b) := by
    funext t z k a b z'
    simp only [StochasticGame.encUpdate, StochasticGame.sec4Update, levelLaw, id,
      StochasticGame.drift]
    exact (PMF.map_id _).symm
  have hmeas : Γ.sec4Measure ε M lamLog (StochasticGame.sec4Act ε M lamLog x) τ z₁ =
      Γ.playMeasure 0 (Γ.encUpdate ε M lamLog id (fun k _ => k) (fun z _ a b => Γ.r z a b))
        (StochasticGame.encAct ε M lamLog id x) τ z₁ := by
    rw [StochasticGame.sec4Measure, hupd]
    rfl
  obtain ⟨h23, h24, -⟩ := hM₂' M hMM₂ hV1 V hV0 hVz' x hx id (fun k _ => k)
    (fun z _ a b => Γ.r z a b) 0 (fun _ _ => rfl) rfl
    (fun z _ a b => hr z a b) (fun _ _ _ _ => rfl) (fun _ _ _ => le_rfl) τ z₁ _ hmeas n hn
  have hsM : ∀ k : ℕ, (sOf ε M k = M ↔ k = 0) := by
    intro k
    constructor
    · intro h
      by_contra hk
      have hg : 1 < gammaEps ε := by unfold gammaEps; linarith
      have : 1 < gammaEps ε ^ k := one_lt_pow₀ hg hk
      unfold sOf at h
      nlinarith
    · rintro rfl; simp [sOf]
  refine ⟨?_, ?_, ?_⟩
  · simp only [id] at h23 h24
    refine le_trans ?_ h23
    have := le_max_left (Γ.limValue z₁) 0
    simp only [hVdef]
    linarith
  · rw [neg_div, neg_le_neg_iff]
    refine le_of_eq_of_le ?_ h24
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [hsM]
    rfl
  · intro hn72
    have hlamM : 0 < lamLog M := by
      unfold lamLog; positivity
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hn72
    nlinarith

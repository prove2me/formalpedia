-- Prove2me | solution 1 for You2015.Asymp.pathwise_integrability_and_liminf
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:58:05.523731+00:00
-- url     : https://prove2.me/submissions/b6a9a537-d852-41f8-a7e3-d143d08d25ab

import Definitions.hex_37.hex_b8.Def_You2015_Asymp_Lib_Hinf

/-! Milestone (3.24)–(3.25): `E∫₀^∞|x|² < ∞`, `∫₀^∞|x|² < ∞` a.s., `liminf |x(t)| = 0` a.s. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace You2015.Asymp.Lib

open You2015.Shared

theorem m37_measurable_x {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ} {𝓕 : Filtration ℝ≥0 mΩ}
    {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hx : IsStronglyProgressive 𝓕 x) : Measurable (fun z : ℝ≥0 × Ω => x z.1 z.2) := by
  have hk : ∀ k : ℕ, Measurable (fun z : ℝ≥0 × Ω => x (min z.1 k) z.2) := by
    intro k
    have h1 := (hx (k : ℝ≥0)).measurable
    have h2 : Measurable[Subtype.instMeasurableSpace.prod mΩ]
        (fun p : Set.Iic (k : ℝ≥0) × Ω => x p.1 p.2) :=
      h1.mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (𝓕.le _))) le_rfl
    have h3 : Measurable (fun z : ℝ≥0 × Ω =>
        ((⟨min z.1 k, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic (k : ℝ≥0)), z.2)) :=
      ((measurable_fst.min measurable_const).subtype_mk).prodMk measurable_snd
    exact h2.comp h3
  refine measurable_of_tendsto_metrizable hk ?_
  rw [tendsto_pi_nhds]
  intro z
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈z.1⌉₊] with k hk
  have : z.1 ≤ (k : ℝ≥0) := (Nat.le_ceil z.1).trans (by exact_mod_cast hk)
  simp [min_eq_left this]

/-- A nonnegative function with finite integral on `[0, ∞)` is frequently small. -/
theorem m37_frequently_small {E : Type*} [NormedAddCommGroup E] {y : ℝ≥0 → E}
    (h : ∫⁻ t in Set.Ici (0 : ℝ), ‖y t.toNNReal‖ₑ ^ 2 < ⊤) :
    ∀ ε : ℝ, 0 < ε → ∃ᶠ t in atTop, ‖y t‖ < ε := by
  intro ε hε
  by_contra hcon
  rw [Filter.not_frequently] at hcon
  obtain ⟨T0, hT0⟩ := Filter.eventually_atTop.1 hcon
  have hev : ∀ t : ℝ≥0, T0 ≤ t → ε ≤ ‖y t‖ := fun t ht => not_lt.1 (hT0 t ht)
  have hge : ∫⁻ t in Set.Ici (T0 : ℝ), ENNReal.ofReal (ε ^ 2) ≤
      ∫⁻ t in Set.Ici (0 : ℝ), ‖y t.toNNReal‖ₑ ^ 2 := by
    calc ∫⁻ t in Set.Ici (T0 : ℝ), ENNReal.ofReal (ε ^ 2)
        ≤ ∫⁻ t in Set.Ici (T0 : ℝ), ‖y t.toNNReal‖ₑ ^ 2 := by
          apply setLIntegral_mono' measurableSet_Ici
          intro t ht
          have ht' : T0 ≤ t.toNNReal := by
            rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ((NNReal.coe_nonneg T0).trans ht)]
            exact ht
          have := hev _ ht'
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (by nlinarith)
      _ ≤ _ := lintegral_mono_set (Set.Ici_subset_Ici.2 (NNReal.coe_nonneg T0))
  rw [setLIntegral_const, Real.volume_Ici, ENNReal.mul_top] at hge
  · exact absurd (lt_of_le_of_lt hge h) (lt_irrefl _)
  · exact (ENNReal.ofReal_pos.2 (by positivity)).ne'

theorem m37_pathwise_integrability_and_liminf
    {n m N : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (hΓ : You2015.Shared.IsGenerator Γ)
    (f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n))
    (K₁ K₂ K₃ : ℝ) (h21 : Assumption21 f g K₁ K₂) (h22 : Assumption22 u K₃)
    (U Ut : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → ℝ)
    (Ux : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
    (Uxx : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
    (hU : C21 U Ut Ux Uxx) (lam₁ lam₂ : ℝ) (h31 : Assumption31 Γ f u g U Ut Ux Uxx lam₁ lam₂)
    (τ : ℝ≥0) (h35 : Condition35 K₁ K₂ K₃ lam₁ lam₂ τ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (r₀ : Fin N)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : You2015.Shared.HybridSetup P m N Γ r₀) (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (hx : You2015.Shared.SolvesSampledHybridSDE S f u g τ x₀ x) :
    (∫⁻ ω, ∫⁻ t in Set.Ici (0 : ℝ), ‖x t.toNNReal ω‖ₑ ^ 2 ∂volume ∂P < ⊤) ∧
      (∀ᵐ ω ∂P, ∫⁻ t in Set.Ici (0 : ℝ), ‖x t.toNNReal ω‖ₑ ^ 2 < ⊤) ∧
      ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∃ᶠ t in atTop, ‖x t ω‖ < ε := by
  obtain ⟨J, hJ⟩ := isSol_of_solves hx
  have hinf := h_inf_lib hΓ h21 h22 hU h31 h35 hJ
  have hm := m37_measurable_x hJ.prog
  have hm2 : Measurable (fun z : ℝ × Ω => ‖x z.1.toNNReal z.2‖ₑ ^ 2) :=
    ((hm.comp (measurable_real_toNNReal.prodMap measurable_id)).enorm).pow_const 2
  have hswap : ∫⁻ ω, ∫⁻ t in Set.Ici (0 : ℝ), ‖x t.toNNReal ω‖ₑ ^ 2 ∂volume ∂P =
      ∫⁻ t in Set.Ici (0 : ℝ), ∫⁻ ω, ‖x t.toNNReal ω‖ₑ ^ 2 ∂P :=
    lintegral_lintegral_swap (hm2.comp measurable_swap).aemeasurable
  have h1 : ∫⁻ ω, ∫⁻ t in Set.Ici (0 : ℝ), ‖x t.toNNReal ω‖ₑ ^ 2 ∂volume ∂P < ⊤ := by
    rw [hswap]; exact hinf
  have h2 : ∀ᵐ ω ∂P, ∫⁻ t in Set.Ici (0 : ℝ), ‖x t.toNNReal ω‖ₑ ^ 2 < ⊤ :=
    ae_lt_top' (hm2.comp measurable_swap).lintegral_prod_right'.aemeasurable h1.ne
  refine ⟨h1, h2, ?_⟩
  filter_upwards [h2] with ω hω
  exact m37_frequently_small hω

end You2015.Asymp.Lib

open You2015.Asymp

theorem solution
    {n m N : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (hΓ : You2015.Shared.IsGenerator Γ)
    (f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n))
    (K₁ K₂ K₃ : ℝ) (h21 : Assumption21 f g K₁ K₂) (h22 : Assumption22 u K₃)
    (U Ut : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → ℝ)
    (Ux : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
    (Uxx : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
    (hU : C21 U Ut Ux Uxx) (lam₁ lam₂ : ℝ) (h31 : Assumption31 Γ f u g U Ut Ux Uxx lam₁ lam₂)
    (τ : ℝ≥0) (h35 : Condition35 K₁ K₂ K₃ lam₁ lam₂ τ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (r₀ : Fin N)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : You2015.Shared.HybridSetup P m N Γ r₀) (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (hx : You2015.Shared.SolvesSampledHybridSDE S f u g τ x₀ x) :
    (∫⁻ ω, ∫⁻ t in Set.Ici (0 : ℝ), ‖x t.toNNReal ω‖ₑ ^ 2 ∂volume ∂P < ⊤) ∧
      (∀ᵐ ω ∂P, ∫⁻ t in Set.Ici (0 : ℝ), ‖x t.toNNReal ω‖ₑ ^ 2 < ⊤) ∧
      ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∃ᶠ t in atTop, ‖x t ω‖ < ε :=
  You2015.Asymp.Lib.m37_pathwise_integrability_and_liminf Γ hΓ f u g K₁ K₂ K₃ h21 h22 U Ut Ux Uxx hU lam₁ lam₂ h31 τ h35 x₀ r₀ P S x hx

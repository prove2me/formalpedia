-- Prove2me | solution 1 for ParetoDDO.theta_star_exists
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:07:33.823864+00:00
-- url     : https://prove2.me/submissions/923117e6-48d1-4912-bbbc-2917cdce571a

import Mathlib
import Definitions.hex_5f.hex_27.Def_ParetoDDO_Setting
import Definitions.hex_16.hex_a4.Def_ParetoDDO_Statistic
import Definitions.hex_68.hex_e7.Def_ParetoDDO_RateFunction
import Definitions.hex_57.hex_30.Def_ParetoDDO_DRPredictor

open MeasureTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

open ParetoDDO

/-- The rate function vanishes at the limit of the statistic. -/
theorem ParetoDDO.aux_rate_zero
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Vec d → Measure Ω) (Θ : Set (Vec d))
    (Ŝ : ℕ → Ω → Vec d) (S : Set (Vec d)) (Sinf : Vec d → Vec d)
    (hSclosed : IsClosed S) (hSmem : ∀ T, 1 ≤ T → ∀ ω, Ŝ T ω ∈ S)
    (I : Vec d → Vec d → ℝ≥0∞) (hLDP : IsLDP P Θ Ŝ S I)
    (hIrate : IsRateFunction S Θ I)
    (θ₀ : Vec d) (hθ₀ : θ₀ ∈ Θ) (hprob : IsProbabilityMeasure (P θ₀)) (hs₀ : Sinf θ₀ ∈ S)
    (hconv : TendstoInMeasure (P θ₀) Ŝ atTop (fun _ => Sinf θ₀)) :
    I (Sinf θ₀) θ₀ = 0 := by
  by_contra hne
  have hpos : 0 < I (Sinf θ₀) θ₀ := pos_iff_ne_zero.mpr hne
  obtain ⟨y, hy0, hy⟩ := exists_between hpos
  have hlsc := hIrate θ₀ (subset_closure hθ₀) (Sinf θ₀) hs₀ y hy
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hlsc
  set D : Set (Vec d) := Metric.closedBall (Sinf θ₀) (ε / 2) ∩ S with hD
  have hDclosed : IsClosed D := Metric.isClosed_closedBall.inter hSclosed
  have hDS : D ⊆ S := Set.inter_subset_right
  have hup := (hLDP θ₀ hθ₀ D hDclosed.measurableSet hDS).2
  rw [hDclosed.closure_eq, Set.inter_eq_left.mpr hDS] at hup
  -- the infimum is at least y
  have hinf : y ≤ ⨅ s ∈ D, I s θ₀ := by
    refine le_iInf₂ fun s hs => ?_
    have : s ∈ Metric.ball (Sinf θ₀) ε ∩ S :=
      ⟨Metric.closedBall_subset_ball (by linarith) hs.1, hs.2⟩
    exact (hball this).le
  -- the limsup is at least 0
  have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := by simp; linarith
  have hsmall := hconv _ hε2
  have hev : ∀ᶠ T in atTop, (1 / 2 : ℝ≥0∞) ≤ P θ₀ (Ŝ T ⁻¹' D) := by
    have h1 : ∀ᶠ T in atTop, P θ₀ {x | ENNReal.ofReal (ε / 2) ≤ edist (Ŝ T x) (Sinf θ₀)}
        < 1 / 2 := (tendsto_order.1 hsmall).2 _ (by simp)
    filter_upwards [h1, eventually_ge_atTop 1] with T hT hT1
    have hcover : (Set.univ : Set Ω) ⊆ (Ŝ T ⁻¹' D) ∪
        {x | ENNReal.ofReal (ε / 2) ≤ edist (Ŝ T x) (Sinf θ₀)} := by
      intro ω _
      by_cases h : ENNReal.ofReal (ε / 2) ≤ edist (Ŝ T ω) (Sinf θ₀)
      · exact Or.inr h
      · left
        refine ⟨?_, hSmem T hT1 ω⟩
        rw [Metric.mem_closedBall]
        rw [not_le, edist_dist, ENNReal.ofReal_lt_ofReal_iff (by linarith)] at h
        exact h.le
    have hle : (1 : ℝ≥0∞) ≤ P θ₀ (Ŝ T ⁻¹' D) +
        P θ₀ {x | ENNReal.ofReal (ε / 2) ≤ edist (Ŝ T x) (Sinf θ₀)} := by
      calc (1 : ℝ≥0∞) = P θ₀ Set.univ := by simp
        _ ≤ _ := (measure_mono hcover).trans (measure_union_le _ _)
    by_contra hlt
    rw [not_le] at hlt
    have : P θ₀ (Ŝ T ⁻¹' D) +
        P θ₀ {x | ENNReal.ofReal (ε / 2) ≤ edist (Ŝ T x) (Sinf θ₀)} < 1 / 2 + 1 / 2 :=
      ENNReal.add_lt_add hlt hT
    rw [ENNReal.add_halves] at this
    exact absurd hle (not_le.mpr this)
  have hlow : (0 : EReal) ≤ limsup (fun T : ℕ => (((T : ℝ)⁻¹ : ℝ) : EReal) *
      ENNReal.log (P θ₀ (Ŝ T ⁻¹' D))) atTop := by
    have htend : Tendsto (fun T : ℕ => (((T : ℝ)⁻¹ * Real.log (1 / 2) : ℝ) : EReal)) atTop
        (𝓝 ((0 : ℝ) : EReal)) := by
      apply (continuous_coe_real_ereal.tendsto _).comp
      have : Tendsto (fun T : ℕ => (T : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa using this.mul_const (Real.log (1 / 2))
    have hle : ∀ᶠ T : ℕ in atTop, (((T : ℝ)⁻¹ * Real.log (1 / 2) : ℝ) : EReal) ≤
        (((T : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P θ₀ (Ŝ T ⁻¹' D)) := by
      filter_upwards [hev] with T hT
      have h1 : ((Real.log (1 / 2) : ℝ) : EReal) ≤ ENNReal.log (P θ₀ (Ŝ T ⁻¹' D)) := by
        have : ENNReal.log (ENNReal.ofReal (1 / 2)) = ((Real.log (1 / 2) : ℝ) : EReal) :=
          ENNReal.log_ofReal_of_pos (by norm_num)
        rw [← this]
        apply ENNReal.log_le_log
        have : ENNReal.ofReal (1 / 2) = 1 / 2 := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
        rw [this]; exact hT
      rw [EReal.coe_mul]
      exact mul_le_mul_of_nonneg_left h1 (by exact_mod_cast inv_nonneg.mpr (Nat.cast_nonneg T))
    have := limsup_le_limsup hle
    rw [htend.limsup_eq] at this
    simpa using this
  have h0 := hlow.trans hup
  have h1 : (((⨅ s ∈ D, I s θ₀ : ℝ≥0∞)) : EReal) ≤ 0 := by
    have := EReal.neg_le_neg_iff.mpr h0
    simpa using this
  have h2 : (⨅ s ∈ D, I s θ₀ : ℝ≥0∞) ≤ 0 := by exact_mod_cast h1
  exact absurd (hinf.trans h2) (not_le.mpr hy0)

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] {m n d : ℕ}
    (ξ : ℕ → Ω → Vec m) (hξ : ∀ t, Measurable (ξ t))
    (P : Vec d → Measure Ω) (Θ : Set (Vec d)) (hP : IsAmbiguitySet P Θ)
    (X : Set (Vec n)) (hX : IsCompact X) (hXne : X.Nonempty)
    (c : Vec n → Vec d → ℝ) (hc : IsModelPredictor X Θ c)
    (Ŝ : ℕ → Ω → Vec d) (S : Set (Vec d)) (Sinf : Vec d → Vec d)
    (hS : IsStatistic ξ P Θ Ŝ S Sinf)
    (I : Vec d → Vec d → ℝ≥0∞) (hLDP : IsLDP P Θ Ŝ S I)
    (hIreg : IsRegularRateFunction S Θ Sinf I)
    (r : ℝ) (hr : 0 < r)
    (θ₀ : Vec d) (hθ₀ : θ₀ ∈ Θ) (x₀ : Vec n) (hx₀ : x₀ ∈ X) (ε : ℝ) (hε : 0 < ε) :
    ∃ θ' ∈ Θ, I (Sinf θ₀) θ' < ENNReal.ofReal r ∧
      drPredictor c Θ I r x₀ (Sinf θ₀) < c x₀ θ' + ε := by
  have hI0 : I (Sinf θ₀) θ₀ = 0 :=
    ParetoDDO.aux_rate_zero P Θ Ŝ S Sinf hS.isClosed hS.mem I hLDP hIreg.isRateFunction θ₀ hθ₀
      (hP.isProbabilityMeasure θ₀ hθ₀) (hS.mapsTo hθ₀) (hS.tendstoInMeasure θ₀ hθ₀)
  set ρ : ℝ≥0 := r.toNNReal with hρ
  have hρpos : 0 < ρ := Real.toNNReal_pos.mpr hr
  have hofReal : ENNReal.ofReal r = (ρ : ℝ≥0∞) := rfl
  have hrad := hIreg.radial (Sinf θ₀) ⟨θ₀, hθ₀, rfl⟩ ρ hρpos
  set G : Set (Vec d) := {θ | θ ∈ Θ ∧ I (Sinf θ₀) θ < ρ} with hG
  set F : Set (Vec d) := {θ | θ ∈ closure Θ ∧ I (Sinf θ₀) θ ≤ ρ} with hF
  have hθ₀G : θ₀ ∈ G := ⟨hθ₀, by rw [hI0]; exact_mod_cast hρpos⟩
  have hθ₀F : θ₀ ∈ F := by rw [← hrad]; exact subset_closure hθ₀G
  have hex : ∃ θ ∈ closure Θ, I (Sinf θ₀) θ ≤ ENNReal.ofReal r := ⟨θ₀, hθ₀F.1, hθ₀F.2⟩
  have hdr : drPredictor c Θ I r x₀ (Sinf θ₀) = sSup ((fun θ => c x₀ θ) '' F) := by
    unfold drPredictor
    rw [if_pos hex]
    rfl
  rw [hdr]
  have hne : ((fun θ => c x₀ θ) '' F).Nonempty := ⟨_, θ₀, hθ₀F, rfl⟩
  obtain ⟨_, ⟨θ, hθF, rfl⟩, hθ⟩ := exists_lt_of_lt_csSup hne
    (show sSup ((fun θ => c x₀ θ) '' F) - ε / 2 < sSup ((fun θ => c x₀ θ) '' F) by linarith)
  have hcont : ContinuousOn (fun θ => c x₀ θ) (closure Θ) := by
    have h1 := hc.uniformContinuousOn.continuousOn
    have h2 : ContinuousOn (fun θ : Vec d => (x₀, θ)) (closure Θ) := by fun_prop
    exact h1.comp h2 (fun θ hθ => ⟨hx₀, hθ⟩)
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousOn_iff.mp hcont θ hθF.1 (ε / 2) (by linarith)
  have hθcl : θ ∈ closure G := by rw [hrad]; exact hθF
  obtain ⟨θ', hθ'G, hdist⟩ := Metric.mem_closure_iff.mp hθcl δ hδ
  refine ⟨θ', hθ'G.1, hθ'G.2, ?_⟩
  have := hδc θ' (subset_closure hθ'G.1) (by rw [dist_comm]; exact hdist)
  rw [Real.dist_eq] at this
  have := abs_lt.mp this
  simp only at hθ ⊢
  linarith [this.1]

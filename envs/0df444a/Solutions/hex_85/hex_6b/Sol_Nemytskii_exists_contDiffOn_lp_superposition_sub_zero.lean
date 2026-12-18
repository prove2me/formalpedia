-- Prove2me | solution 1 for Nemytskii.exists_contDiffOn_lp_superposition_sub_zero
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-17T22:16:19.537143+00:00
-- url     : https://prove2.me/submissions/59bdbea4-0693-483e-a479-bddef4a8a419

import Mathlib
import Theorems.hex_b0.hex_1a.Thm_Nemytskii_contDiffOn_one_of_norm_sub_sub_le_sq
import Theorems.hex_19.hex_e2.Thm_Nemytskii_aestronglyMeasurable_fderiv_apply
import Theorems.hex_fa.hex_51.Thm_Nemytskii_norm_bounds_sub_zero_of_iteratedFDeriv_le

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal
open scoped ENNReal

/-!
# SUP f36a28cd: `Lᵖ` plumbing (domination, CLMs from a.e.-linear families)
-/


noncomputable section

namespace Nemytskii

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}

lemma ae_mem_of_measure_compl {Ω : Set α} (hμ : μ Ωᶜ = 0) : ∀ᵐ z ∂μ, z ∈ Ω := by
  rw [ae_iff]; exact hμ

lemma aestronglyMeasurable_of_continuousOn' [TopologicalSpace α] [OpensMeasurableSpace α]
    [SecondCountableTopology α] {β : Type*} [TopologicalSpace β]
    [TopologicalSpace.PseudoMetrizableSpace β] {Ω : Set α} (hΩ : IsOpen Ω) (hμ : μ Ωᶜ = 0)
    {f : α → β} (hf : ContinuousOn f Ω) : AEStronglyMeasurable f μ := by
  rw [← Measure.restrict_eq_self_of_ae_mem (ae_mem_of_measure_compl hμ)]
  exact hf.aestronglyMeasurable hΩ.measurableSet

lemma eLpNorm_const_mul_norm {G : Type*} [NormedAddCommGroup G] (g : α → G) {c : ℝ}
    (hc : 0 ≤ c) : eLpNorm (fun z => c * ‖g z‖) p μ = ENNReal.ofReal c * eLpNorm g p μ := by
  have : (fun z => c * ‖g z‖) = c • (fun z => ‖g z‖) := rfl
  rw [this, eLpNorm_const_smul, eLpNorm_norm, Real.enorm_eq_ofReal hc]

lemma eLpNorm_le_of_ae_le_three [Fact (1 ≤ p)] {F G₁ G₂ G₃ : Type*} [NormedAddCommGroup F]
    [NormedAddCommGroup G₁] [NormedAddCommGroup G₂] [NormedAddCommGroup G₃] {f : α → F}
    {g₁ : α → G₁} {g₂ : α → G₂} {g₃ : α → G₃} (h₁ : AEStronglyMeasurable g₁ μ)
    (h₂ : AEStronglyMeasurable g₂ μ) (h₃ : AEStronglyMeasurable g₃ μ) {c₁ c₂ c₃ B₁ B₂ B₃ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (hg₁ : eLpNorm g₁ p μ ≤ ENNReal.ofReal B₁) (hg₂ : eLpNorm g₂ p μ ≤ ENNReal.ofReal B₂)
    (hg₃ : eLpNorm g₃ p μ ≤ ENNReal.ofReal B₃)
    (h : ∀ᵐ z ∂μ, ‖f z‖ ≤ c₁ * ‖g₁ z‖ + c₂ * ‖g₂ z‖ + c₃ * ‖g₃ z‖) :
    eLpNorm f p μ ≤ ENNReal.ofReal (c₁ * B₁ + c₂ * B₂ + c₃ * B₃) := by
  have hp : 1 ≤ p := Fact.out
  have m₁ : AEStronglyMeasurable (fun z => c₁ * ‖g₁ z‖) μ := h₁.norm.const_mul c₁
  have m₂ : AEStronglyMeasurable (fun z => c₂ * ‖g₂ z‖) μ := h₂.norm.const_mul c₂
  have m₃ : AEStronglyMeasurable (fun z => c₃ * ‖g₃ z‖) μ := h₃.norm.const_mul c₃
  calc eLpNorm f p μ ≤ eLpNorm (fun z => c₁ * ‖g₁ z‖ + c₂ * ‖g₂ z‖ + c₃ * ‖g₃ z‖) p μ :=
        eLpNorm_mono_ae_real h
    _ ≤ eLpNorm (fun z => c₁ * ‖g₁ z‖ + c₂ * ‖g₂ z‖) p μ + eLpNorm (fun z => c₃ * ‖g₃ z‖) p μ :=
        eLpNorm_add_le (m₁.add m₂) m₃ hp
    _ ≤ eLpNorm (fun z => c₁ * ‖g₁ z‖) p μ + eLpNorm (fun z => c₂ * ‖g₂ z‖) p μ +
          eLpNorm (fun z => c₃ * ‖g₃ z‖) p μ := by
        gcongr; exact eLpNorm_add_le m₁ m₂ hp
    _ = ENNReal.ofReal c₁ * eLpNorm g₁ p μ + ENNReal.ofReal c₂ * eLpNorm g₂ p μ +
          ENNReal.ofReal c₃ * eLpNorm g₃ p μ := by
        rw [eLpNorm_const_mul_norm g₁ hc₁, eLpNorm_const_mul_norm g₂ hc₂,
          eLpNorm_const_mul_norm g₃ hc₃]
    _ ≤ ENNReal.ofReal c₁ * ENNReal.ofReal B₁ + ENNReal.ofReal c₂ * ENNReal.ofReal B₂ +
          ENNReal.ofReal c₃ * ENNReal.ofReal B₃ := by gcongr
    _ = ENNReal.ofReal (c₁ * B₁ + c₂ * B₂ + c₃ * B₃) := by
        rw [← ENNReal.ofReal_mul hc₁, ← ENNReal.ofReal_mul hc₂, ← ENNReal.ofReal_mul hc₃,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]

lemma Lp_norm_le_of_ae_eq [Fact (1 ≤ p)] {F : Type*} [NormedAddCommGroup F] (u : Lp F p μ)
    {f : α → F} (hu : u =ᵐ[μ] f) {B : ℝ} (hB : 0 ≤ B) (hf : eLpNorm f p μ ≤ ENNReal.ofReal B) :
    ‖u‖ ≤ B := by
  rw [Lp.norm_def, eLpNorm_congr_ae hu]
  exact ENNReal.toReal_le_of_le_ofReal hB hf

lemma eLpNorm_le_ofReal_norm [Fact (1 ≤ p)] {F : Type*} [NormedAddCommGroup F] (u : Lp F p μ) :
    eLpNorm u p μ ≤ ENNReal.ofReal ‖u‖ := by
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u)]

lemma exists_clm_lp_of_ae_linear [Fact (1 ≤ p)] {X F : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : X → α → F)
    (hm : ∀ h, MemLp (φ h) p μ) (hadd : ∀ h h', φ (h + h') =ᵐ[μ] φ h + φ h')
    (hsmul : ∀ (c : ℝ) h, φ (c • h) =ᵐ[μ] c • φ h) (B : ℝ)
    (hB : ∀ h, eLpNorm (φ h) p μ ≤ ENNReal.ofReal (B * ‖h‖)) :
    ∃ L : X →L[ℝ] Lp F p μ, ∀ h, L h =ᵐ[μ] φ h := by
  let L₀ : X →ₗ[ℝ] Lp F p μ :=
    { toFun := fun h => (hm h).toLp
      map_add' := fun h h' => by
        rw [← MemLp.toLp_add]; exact MemLp.toLp_congr _ _ (hadd h h')
      map_smul' := fun c h => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; exact MemLp.toLp_congr _ _ (hsmul c h) }
  refine ⟨L₀.mkContinuous (max B 0) fun h => ?_, fun h => (hm h).coeFn_toLp⟩
  refine Lp_norm_le_of_ae_eq _ (hm h).coeFn_toLp (by positivity) ((hB h).trans ?_)
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

open Classical in
/-- An `Lᵖ` class of `f` when `f ∈ Lᵖ`, else `0`. -/
def toLpOrZero [Fact (1 ≤ p)] {F : Type*} [NormedAddCommGroup F] (μ : Measure α) (f : α → F) :
    Lp F p μ :=
  if h : MemLp f p μ then h.toLp else 0

lemma coeFn_toLpOrZero [Fact (1 ≤ p)] {F : Type*} [NormedAddCommGroup F] {f : α → F}
    (hf : MemLp f p μ) : (toLpOrZero (p := p) μ f : α → F) =ᵐ[μ] f := by
  classical
  unfold toLpOrZero; rw [dif_pos hf]; exact hf.coeFn_toLp

lemma eventually_add_inv_smul_mem {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) (h : X) :
    ∀ᶠ n : ℕ in atTop, x + ((n : ℝ) + 1)⁻¹ • h ∈ U := by
  have ht : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
    simpa [one_div] using this
  have : Tendsto (fun n : ℕ => x + ((n : ℝ) + 1)⁻¹ • h) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.add (ht.smul_const h)
  exact this.eventually (hU.mem_nhds hx)

end Nemytskii

/-!
# SUP f36a28cd, child A: `C¹` superposition `(p, y) ↦ G(p, ·, ι y) - G(p, ·, 0)` into `L⁴`
-/


noncomputable section

namespace Nemytskii

set_option maxHeartbeats 1000000 in
theorem exists_contDiffOn_lp_superposition_sub_zero_aux
    {α : Type} [PseudoMetricSpace α] [SecondCountableTopology α]
    [MeasurableSpace α] [BorelSpace α] [Fact (1 ≤ (4 : ℝ≥0∞))] (μ : Measure α) (Ω : Set α)
    (hΩ : IsOpen Ω) (hμ : μ Ωᶜ = 0)
    {Λ Y E F' : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (ι : Y →ₗ[ℝ] (α → E)) (C : ℝ) (hιc : ∀ y, ContinuousOn (ι y) Ω)
    (hιs : ∀ y, ∀ z ∈ Ω, ‖ι y z‖ ≤ C * ‖y‖)
    (hιL : ∀ y, eLpNorm (ι y) 4 μ ≤ ENNReal.ofReal (C * ‖y‖))
    (G : Λ → α → E → F') (p₀ : Λ) (r c K ε : ℝ) (hε : 0 < ε)
    (hεc : ∀ y ∈ ball (0 : Y) ε, ∀ z ∈ Ω, ‖ι y z‖ < c)
    (hcont : ∀ p ∈ ball p₀ r,
      ContinuousOn (fun w : α × E => G p w.1 w.2) (Ω ×ˢ ball (0 : E) c))
    (hsmooth : ∀ z ∈ Ω,
      ContDiffOn ℝ 3 (fun w : Λ × E => G w.1 z w.2) (ball p₀ r ×ˢ ball (0 : E) c))
    (hbd : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ z ∈ Ω, ∀ w ∈ ball p₀ r ×ˢ ball (0 : E) c,
      ‖iteratedFDeriv ℝ k (fun w : Λ × E => G w.1 z w.2) w‖ ≤ K) :
    ∃ T : Λ × Y → Lp F' 4 μ, ContDiffOn ℝ 1 T (ball p₀ r ×ˢ ball (0 : Y) ε) ∧
      ∀ w ∈ ball p₀ r ×ˢ ball (0 : Y) ε, ∀ᵐ z ∂μ, T w z = G w.1 z (ι w.2 z) - G w.1 z 0 := by
  have hUo : IsOpen (ball p₀ r ×ˢ ball (0 : Y) ε) := isOpen_ball.prod isOpen_ball
  have hC' : 0 ≤ max C 0 := le_max_right _ _
  have hK' : 0 ≤ max K 0 := le_max_right _ _
  have hιs' : ∀ y, ∀ z ∈ Ω, ‖ι y z‖ ≤ max C 0 * ‖y‖ := fun y z hz =>
    (hιs y z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hιL' : ∀ y, eLpNorm (ι y) 4 μ ≤ ENNReal.ofReal (max C 0 * ‖y‖) := fun y =>
    (hιL y).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
  have hae : ∀ᵐ z ∂μ, z ∈ Ω := ae_mem_of_measure_compl hμ
  have hιm : ∀ y, AEStronglyMeasurable (ι y) μ := fun y =>
    aestronglyMeasurable_of_continuousOn' hΩ hμ (hιc y)
  have hιMem : ∀ y, MemLp (ι y) 4 μ := fun y =>
    ⟨hιm y, (hιL' y).trans_lt ENNReal.ofReal_lt_top⟩
  have h0c : ∀ z ∈ Ω, (0 : E) ∈ ball (0 : E) c := fun z hz => by
    have := hεc 0 (mem_ball_self hε) z hz
    rw [map_zero, Pi.zero_apply, norm_zero] at this
    exact mem_ball_self this
  have hιb : ∀ y ∈ ball (0 : Y) ε, ∀ z ∈ Ω, ι y z ∈ ball (0 : E) c := fun y hy z hz => by
    rw [mem_ball_zero_iff]; exact hεc y hy z hz
  have PT := fun (z : α) (hz : z ∈ Ω) (p dp : Λ) (a da : E) (hp : p ∈ ball p₀ r)
      (ha : a ∈ ball (0 : E) c) =>
    norm_bounds_sub_zero_of_iteratedFDeriv_le (dp := dp) (da := da) isOpen_ball (convex_ball p₀ r)
      isOpen_ball (convex_ball 0 c) (hsmooth z hz)
      (fun k h1 h3 w hw => (hbd k h1 h3 z hz w hw).trans (le_max_left K 0)) (h0c z hz) hp ha
  -- the values
  have hcomp : ∀ p ∈ ball p₀ r, ∀ y ∈ ball (0 : Y) ε, ContinuousOn (fun z => G p z (ι y z)) Ω :=
    fun p hp y hy => (hcont p hp).comp (continuousOn_id.prodMk (hιc y))
      (fun z hz => ⟨hz, hιb y hy z hz⟩)
  have hcomp0 : ∀ p ∈ ball p₀ r, ContinuousOn (fun z => G p z 0) Ω := fun p hp => by
    simpa using hcomp p hp 0 (mem_ball_self hε)
  let val : Λ × Y → α → F' := fun x z => G x.1 z (ι x.2 z) - G x.1 z 0
  have hvm : ∀ x ∈ ball p₀ r ×ˢ ball (0 : Y) ε, AEStronglyMeasurable (val x) μ :=
    fun x hx => aestronglyMeasurable_of_continuousOn' hΩ hμ
      ((hcomp x.1 hx.1 x.2 hx.2).sub (hcomp0 x.1 hx.1))
  have hvMem : ∀ x ∈ ball p₀ r ×ˢ ball (0 : Y) ε, MemLp (val x) 4 μ := by
    intro x hx
    refine (hιMem x.2).of_le_mul (c := max K 0) (hvm x hx) ?_
    filter_upwards [hae] with z hz
    exact (PT z hz x.1 0 (ι x.2 z) 0 hx.1 (hιb x.2 hx.2 z hz)).1
  let T : Λ × Y → Lp F' 4 μ := fun x => toLpOrZero μ (val x)
  have hT : ∀ x ∈ ball p₀ r ×ˢ ball (0 : Y) ε, (T x : α → F') =ᵐ[μ] val x := fun x hx =>
    coeFn_toLpOrZero (hvMem x hx)
  -- the derivative
  let Gz : α → Λ × E → F' := fun z w => G w.1 z w.2
  let φ : Λ × Y → Λ × Y → α → F' := fun x h z =>
    fderiv ℝ (Gz z) (x.1, ι x.2 z) (h.1, ι h.2 z) - fderiv ℝ (Gz z) (x.1, 0) (h.1, 0)
  have hdiff : ∀ z ∈ Ω, ∀ p ∈ ball p₀ r, ∀ a ∈ ball (0 : E) c, DifferentiableAt ℝ (Gz z) (p, a) :=
    fun z hz p hp a ha => ((hsmooth z hz).differentiableOn (by norm_num) (p, a)
      ⟨hp, ha⟩).differentiableAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hp, ha⟩)
  have hφm : ∀ x ∈ ball p₀ r ×ˢ ball (0 : Y) ε, ∀ h, AEStronglyMeasurable (φ x h) μ := by
    intro x hx h
    have hev := eventually_add_inv_smul_mem hUo hx h
    refine AEStronglyMeasurable.sub ?_ ?_
    · refine aestronglyMeasurable_fderiv_apply Gz (fun z => (x.1, ι x.2 z))
        (fun z => (h.1, ι h.2 z)) ?_ ?_ ?_
      · filter_upwards [hae] with z hz
        exact hdiff z hz x.1 hx.1 _ (hιb x.2 hx.2 z hz)
      · filter_upwards [hev] with n hn
        have e : (fun z => Gz z ((x.1, ι x.2 z) + ((n : ℝ) + 1)⁻¹ • (h.1, ι h.2 z))) =
            fun z => G (x + ((n : ℝ) + 1)⁻¹ • h).1 z (ι (x + ((n : ℝ) + 1)⁻¹ • h).2 z) := by
          funext z; simp [Gz, map_add, map_smul]
        rw [e]
        exact aestronglyMeasurable_of_continuousOn' hΩ hμ (hcomp _ hn.1 _ hn.2)
      · exact aestronglyMeasurable_of_continuousOn' hΩ hμ (hcomp x.1 hx.1 x.2 hx.2)
    · refine aestronglyMeasurable_fderiv_apply Gz (fun _ => (x.1, (0 : E)))
        (fun _ => (h.1, (0 : E))) ?_ ?_ ?_
      · filter_upwards [hae] with z hz
        exact hdiff z hz x.1 hx.1 _ (h0c z hz)
      · filter_upwards [hev] with n hn
        have e : (fun z => Gz z ((x.1, (0 : E)) + ((n : ℝ) + 1)⁻¹ • (h.1, (0 : E)))) =
            fun z => G (x + ((n : ℝ) + 1)⁻¹ • h).1 z 0 := by
          funext z; simp [Gz]
        rw [e]
        exact aestronglyMeasurable_of_continuousOn' hΩ hμ (hcomp0 _ hn.1)
      · exact aestronglyMeasurable_of_continuousOn' hΩ hμ (hcomp0 x.1 hx.1)
  have hφb : ∀ x ∈ ball p₀ r ×ˢ ball (0 : Y) ε, ∀ h, ∀ z ∈ Ω,
      ‖φ x h z‖ ≤ max K 0 * ‖h.1‖ * ‖ι x.2 z‖ + max K 0 * ‖ι h.2 z‖ + 0 * ‖ι h.2 z‖ := by
    intro x hx h z hz
    have := (PT z hz x.1 h.1 (ι x.2 z) (ι h.2 z) hx.1 (hιb x.2 hx.2 z hz)).2.1
    simp only [zero_mul, add_zero]
    refine this.trans (le_of_eq ?_)
    ring
  have hφL : ∀ x ∈ ball p₀ r ×ˢ ball (0 : Y) ε, ∀ h, eLpNorm (φ x h) 4 μ ≤
      ENNReal.ofReal ((max K 0 * max C 0 * ‖x.2‖ + max K 0 * max C 0) * ‖h‖) := by
    intro x hx h
    have h3 := eLpNorm_le_of_ae_le_three (f := φ x h) (hιm x.2) (hιm h.2) (hιm h.2)
      (by positivity : 0 ≤ max K 0 * ‖h.1‖) hK' le_rfl (by positivity : 0 ≤ max C 0 * ‖x.2‖)
      (by positivity : 0 ≤ max C 0 * ‖h.2‖) (by positivity : 0 ≤ max C 0 * ‖h.2‖)
      (hιL' x.2) (hιL' h.2) (hιL' h.2)
      (by filter_upwards [hae] with z hz; exact hφb x hx h z hz)
    refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
    have e1 : ‖h.1‖ ≤ ‖h‖ := norm_fst_le h
    have e2 : ‖h.2‖ ≤ ‖h‖ := norm_snd_le h
    have : 0 ≤ max K 0 * max C 0 := by positivity
    nlinarith [norm_nonneg x.2, norm_nonneg h.1, norm_nonneg h.2,
      mul_le_mul_of_nonneg_left e1 (mul_nonneg this (norm_nonneg x.2)),
      mul_le_mul_of_nonneg_left e2 this]
  have hDex : ∀ x ∈ ball p₀ r ×ˢ ball (0 : Y) ε,
      ∃ L : (Λ × Y) →L[ℝ] Lp F' 4 μ, ∀ h, L h =ᵐ[μ] φ x h := by
    intro x hx
    refine exists_clm_lp_of_ae_linear (φ x)
      (fun h => ⟨hφm x hx h, (hφL x hx h).trans_lt ENNReal.ofReal_lt_top⟩) ?_ ?_ _ (hφL x hx)
    · intro h h'
      refine Eventually.of_forall fun z => ?_
      simp only [φ, Pi.add_apply]
      rw [show ((h + h').1, ι (h + h').2 z) = ((h.1, ι h.2 z) + (h'.1, ι h'.2 z) : Λ × E) by
          simp [map_add],
        show ((h + h').1, (0 : E)) = ((h.1, 0) + (h'.1, 0) : Λ × E) by simp, map_add, map_add]
      abel
    · intro a h
      refine Eventually.of_forall fun z => ?_
      simp only [φ, Pi.smul_apply]
      rw [show ((a • h).1, ι (a • h).2 z) = (a • (h.1, ι h.2 z) : Λ × E) by simp [map_smul],
        show ((a • h).1, (0 : E)) = (a • (h.1, 0) : Λ × E) by simp, map_smul, map_smul, smul_sub]
  classical
  let D : Λ × Y → (Λ × Y) →L[ℝ] Lp F' 4 μ := fun x =>
    if hx : x ∈ ball p₀ r ×ˢ ball (0 : Y) ε then (hDex x hx).choose else 0
  have hD : ∀ x ∈ ball p₀ r ×ˢ ball (0 : Y) ε, ∀ h, (D x h : α → F') =ᵐ[μ] φ x h := by
    intro x hx h
    simp only [D, dif_pos hx]
    exact (hDex x hx).choose_spec h
  refine ⟨T, ?_, hT⟩
  refine contDiffOn_one_of_norm_sub_sub_le_sq hUo T D fun x₀ hx₀ => ?_
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hUo x₀ hx₀
  refine ⟨δ, hδ, max K 0 * max C 0 * ε + max K 0 * max C 0 ^ 2 + max K 0 * max C 0, ?_⟩
  intro x hx v hxv
  have hxU := hδU hx
  have hxvU := hδU hxv
  have hrem : ∀ z ∈ Ω, ‖val (x + v) z - val x z - φ x v z‖ ≤
      max K 0 * ‖v.1‖ ^ 2 * ‖ι x.2 z‖ +
        (max K 0 * max C 0 * ‖v.2‖ + max K 0 * ‖v.1‖) * ‖ι v.2 z‖ + 0 * ‖ι v.2 z‖ := by
    intro z hz
    have hp' : x.1 + v.1 ∈ ball p₀ r := hxvU.1
    have ha' : ι x.2 z + ι v.2 z ∈ ball (0 : E) c := by
      have := hιb _ hxvU.2 z hz
      simpa [map_add] using this
    have := (PT z hz x.1 v.1 (ι x.2 z) (ι v.2 z) hxU.1 (hιb x.2 hxU.2 z hz)).2.2 hp' ha'
    have e : val (x + v) z - val x z - φ x v z =
        (Gz z (x.1 + v.1, ι x.2 z + ι v.2 z) - Gz z (x.1 + v.1, 0)) -
          (Gz z (x.1, ι x.2 z) - Gz z (x.1, 0)) -
          (fderiv ℝ (Gz z) (x.1, ι x.2 z) (v.1, ι v.2 z) - fderiv ℝ (Gz z) (x.1, 0) (v.1, 0)) := by
      simp [val, φ, Gz, map_add]
    rw [e]
    refine this.trans ?_
    have hsq : ‖ι v.2 z‖ ^ 2 ≤ max C 0 * ‖v.2‖ * ‖ι v.2 z‖ := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (hιs' v.2 z hz) (norm_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left hsq hK']
  have hL3 := eLpNorm_le_of_ae_le_three (f := fun z => val (x + v) z - val x z - φ x v z)
    (hιm x.2) (hιm v.2) (hιm v.2) (by positivity : 0 ≤ max K 0 * ‖v.1‖ ^ 2)
    (by positivity : 0 ≤ max K 0 * max C 0 * ‖v.2‖ + max K 0 * ‖v.1‖) le_rfl
    (by positivity : 0 ≤ max C 0 * ‖x.2‖) (by positivity : 0 ≤ max C 0 * ‖v.2‖)
    (by positivity : 0 ≤ max C 0 * ‖v.2‖) (hιL' x.2) (hιL' v.2) (hιL' v.2)
    (by filter_upwards [hae] with z hz; exact hrem z hz)
  have hae_eq : (⇑(T (x + v) - T x - D x v) : α → F') =ᵐ[μ]
      fun z => val (x + v) z - val x z - φ x v z := by
    filter_upwards [Lp.coeFn_sub (T (x + v) - T x) (D x v), Lp.coeFn_sub (T (x + v)) (T x),
      hT _ hxvU, hT _ hxU, hD x hxU v] with z h1 h2 h3 h4 h5
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, h4, h5]
  refine Lp_norm_le_of_ae_eq _ hae_eq (by positivity) (hL3.trans (ENNReal.ofReal_le_ofReal ?_))
  have e1 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
  have e2 : ‖v.2‖ ≤ ‖v‖ := norm_snd_le v
  have hy : ‖x.2‖ ≤ ε := by
    have := hxU.2; rw [mem_ball_zero_iff] at this; exact this.le
  set k := max K 0
  set c' := max C 0
  have hkc : 0 ≤ k * c' := by positivity
  have t1 : k * ‖v.1‖ ^ 2 * (c' * ‖x.2‖) ≤ k * c' * ε * ‖v‖ ^ 2 := by
    have : ‖v.1‖ ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) e1 2
    calc k * ‖v.1‖ ^ 2 * (c' * ‖x.2‖) = (k * c') * ‖x.2‖ * ‖v.1‖ ^ 2 := by ring
      _ ≤ (k * c') * ε * ‖v‖ ^ 2 := by gcongr
  have t2 : (k * c' * ‖v.2‖ + k * ‖v.1‖) * (c' * ‖v.2‖) ≤
      (k * c' ^ 2 + k * c') * ‖v‖ ^ 2 := by
    calc (k * c' * ‖v.2‖ + k * ‖v.1‖) * (c' * ‖v.2‖) =
          k * c' ^ 2 * (‖v.2‖ * ‖v.2‖) + k * c' * (‖v.1‖ * ‖v.2‖) := by ring
      _ ≤ k * c' ^ 2 * (‖v‖ * ‖v‖) + k * c' * (‖v‖ * ‖v‖) := by gcongr
      _ = (k * c' ^ 2 + k * c') * ‖v‖ ^ 2 := by ring
  nlinarith [t1, t2]

end Nemytskii

open Nemytskii

theorem solution
    {α : Type} [PseudoMetricSpace α] [SecondCountableTopology α]
    [MeasurableSpace α] [BorelSpace α] [Fact (1 ≤ (4 : ℝ≥0∞))] (μ : Measure α) (Ω : Set α)
    (hΩ : IsOpen Ω) (hμ : μ Ωᶜ = 0)
    {Λ Y E F' : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (ι : Y →ₗ[ℝ] (α → E)) (C : ℝ) (hιc : ∀ y, ContinuousOn (ι y) Ω)
    (hιs : ∀ y, ∀ z ∈ Ω, ‖ι y z‖ ≤ C * ‖y‖)
    (hιL : ∀ y, eLpNorm (ι y) 4 μ ≤ ENNReal.ofReal (C * ‖y‖))
    (G : Λ → α → E → F') (p₀ : Λ) (r c K ε : ℝ) (hε : 0 < ε)
    (hεc : ∀ y ∈ ball (0 : Y) ε, ∀ z ∈ Ω, ‖ι y z‖ < c)
    (hcont : ∀ p ∈ ball p₀ r,
      ContinuousOn (fun w : α × E => G p w.1 w.2) (Ω ×ˢ ball (0 : E) c))
    (hsmooth : ∀ z ∈ Ω,
      ContDiffOn ℝ 3 (fun w : Λ × E => G w.1 z w.2) (ball p₀ r ×ˢ ball (0 : E) c))
    (hbd : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ z ∈ Ω, ∀ w ∈ ball p₀ r ×ˢ ball (0 : E) c,
      ‖iteratedFDeriv ℝ k (fun w : Λ × E => G w.1 z w.2) w‖ ≤ K) :
    ∃ T : Λ × Y → Lp F' 4 μ, ContDiffOn ℝ 1 T (ball p₀ r ×ˢ ball (0 : Y) ε) ∧
      ∀ w ∈ ball p₀ r ×ˢ ball (0 : Y) ε, ∀ᵐ z ∂μ, T w z = G w.1 z (ι w.2 z) - G w.1 z 0 :=
  Nemytskii.exists_contDiffOn_lp_superposition_sub_zero_aux μ Ω hΩ hμ ι C hιc hιs hιL G p₀ r c K ε hε hεc hcont hsmooth hbd

-- Prove2me | solution 1 for GPhNGIDiffusion.OccupationCLT.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:31:20.798849+00:00
-- url     : https://prove2.me/submissions/2d0964bb-514b-4c5d-b0d5-ac97e0983b57

import Mathlib
import Definitions.hex_de.hex_7b.Def_GPhNGIDiffusion_OccupationCLT_Diffusion
import Theorems.hex_ef.hex_4f.Thm_GPhNGIDiffusion_OccupationCLT_drift_lipschitz
import Theorems.hex_42.hex_9f.Thm_GPhNGIDiffusion_OccupationCLT_markov_property
import Theorems.hex_48.hex_69.Thm_GPhNGIDiffusion_OccupationCLT_solution_adapted
import Definitions.hex_49.hex_30.Def_GPhNGIDiffusion_OccupationCLT_Occupation
import Theorems.hex_b9.hex_00.Thm_GPhNGIDiffusion_OccupationCLT_exp_ergodicity
import Theorems.hex_c4.hex_92.Thm_GPhNGIDiffusion_OccupationCLT_lemma_A_1_moments


open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.IM4

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Integral Grönwall. -/
lemma gronwall_int {u α : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hu : Continuous u)
    (hα : MonotoneOn α (Set.Ici 0))
    (h : ∀ t, 0 ≤ t → u t ≤ α t + L * ∫ s in (0:ℝ)..t, u s)
    (T : ℝ) (hT : 0 ≤ T) : u T ≤ α T * Real.exp (L * T) := by
  set f : ℝ → ℝ := fun t => α T + L * ∫ s in (0:ℝ)..t, u s with hf
  have hderiv : ∀ t, HasDerivAt f (L * u t) t := by
    intro t
    have := intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable 0 t)
      (hu.stronglyMeasurableAtFilter _ _) hu.continuousAt
    exact (this.const_mul L).const_add _
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hderiv t).continuousAt
  have key := le_gronwallBound_of_liminf_deriv_right_le (f := f) (f' := fun t => L * u t)
    (δ := α T) (K := L) (ε := 0) (a := 0) (b := T) hfc.continuousOn
    (fun x _ r hr => (hderiv x).hasDerivWithinAt.liminf_right_slope_le hr)
    (by simp [hf]) (by
      intro x hx
      have h1 := h x hx.1
      have h2 : α x ≤ α T := hα hx.1 hT hx.2.le
      simp only [hf, add_zero]
      nlinarith [mul_le_mul_of_nonneg_left (show u x ≤ α T + L * ∫ s in (0:ℝ)..x, u s by linarith) hL])
    T ⟨hT, le_rfl⟩
  rw [sub_zero, gronwallBound_ε0] at key
  have := h T hT
  simp only [hf] at key
  linarith

lemma Cop_nonneg (M : Model d) : 0 ≤ M.Cop := by unfold Model.Cop; positivity

/-- The solution flow is Lipschitz in the initial condition: `|X^x_t − X^y_t| ≤ |x−y| e^{C_op t}`. -/
lemma flow_lip (M : Model d) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hsol : IsSolution M.g M.σ B X) (x y : E d) (ω : Ω) (T : ℝ) (hT : 0 ≤ T) :
    ‖X x T.toNNReal ω - X y T.toNNReal ω‖ ≤ ‖x - y‖ * Real.exp (M.Cop * T) := by
  have hlip := (drift_lipschitz M).1
  have hL := Cop_nonneg M
  set u : ℝ → ℝ := fun s => ‖X x s.toNNReal ω - X y s.toNNReal ω‖ with hu
  have hcx : Continuous fun s : ℝ => X x s.toNNReal ω := (hsol x ω).1.comp continuous_real_toNNReal
  have hcy : Continuous fun s : ℝ => X y s.toNNReal ω := (hsol y ω).1.comp continuous_real_toNNReal
  have huc : Continuous u := continuous_norm.comp (hcx.sub hcy)
  have hgc : Continuous M.g := hlip.continuous
  refine gronwall_int (α := fun _ => ‖x - y‖) hL huc (fun _ _ _ _ _ => le_rfl) ?_ T hT
  intro s hs
  have hsx := (hsol x ω).2 s.toNNReal
  have hsy := (hsol y ω).2 s.toNNReal
  rw [Real.coe_toNNReal s hs] at hsx hsy
  have hix : IntervalIntegrable (fun r : ℝ => M.g (X x r.toNNReal ω)) volume 0 s :=
    (hgc.comp hcx).intervalIntegrable _ _
  have hiy : IntervalIntegrable (fun r : ℝ => M.g (X y r.toNNReal ω)) volume 0 s :=
    (hgc.comp hcy).intervalIntegrable _ _
  have hdiff : X x s.toNNReal ω - X y s.toNNReal ω = (x - y) +
      ∫ r in (0 : ℝ)..s, (M.g (X x r.toNNReal ω) - M.g (X y r.toNNReal ω)) := by
    rw [hsx, hsy, intervalIntegral.integral_sub hix hiy]; abel
  have hbound : ‖∫ r in (0 : ℝ)..s, (M.g (X x r.toNNReal ω) - M.g (X y r.toNNReal ω))‖ ≤
      M.Cop * ∫ r in (0 : ℝ)..s, u r := by
    refine (intervalIntegral.norm_integral_le_integral_norm hs).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hs
      ((continuous_norm.comp ((hgc.comp hcx).sub (hgc.comp hcy))).intervalIntegrable _ _)
      ((continuous_const.mul huc).intervalIntegrable _ _) fun r _ => ?_
    have := hlip.norm_sub_le (X x r.toNNReal ω) (X y r.toNNReal ω)
    rwa [Real.coe_toNNReal _ hL] at this
  show u s ≤ ‖x - y‖ + M.Cop * ∫ r in (0 : ℝ)..s, u r
  simp only [hu]
  rw [hdiff]
  exact (norm_add_le _ _).trans (by linarith)

lemma flow_cont (M : Model d) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hsol : IsSolution M.g M.σ B X) (t : ℝ≥0) (ω : Ω) : Continuous fun x => X x t ω := by
  have h : ∀ x y, dist (X x t ω) (X y t ω) ≤ (Real.exp (M.Cop * t)).toNNReal * dist x y := by
    intro x y
    have := flow_lip M B X hsol x y ω t t.2
    rw [Real.toNNReal_coe] at this
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.exp_pos _).le]
    linarith
  exact (LipschitzWith.of_dist_le_mul h).continuous

lemma joint_meas (M : Model d) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hsol : IsSolution M.g M.σ B X) (hXm : ∀ x s, Measurable (X x s)) (t : ℝ≥0) :
    Measurable (fun p : E d × Ω => X p.1 t p.2) := by
  have h := measurable_uncurry_of_continuous_of_measurable (u := fun x ω => X x t ω)
    (fun ω => flow_cont M B X hsol t ω) (fun x => hXm x t)
  exact h

/-- Function-level invariance: `∫ E h(X^y_t) μ(dy) = ∫ h dμ` for measurable `h ≥ 0`. -/
lemma invariant_lintegral (P : Measure Ω) [IsProbabilityMeasure P] (X : E d → ℝ≥0 → Ω → E d)
    (t : ℝ≥0) (hjoint : Measurable (fun p : E d × Ω => X p.1 t p.2))
    (μ : Measure (E d)) (hμ : IsInvariant P X μ) (h : E d → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ y, ∫⁻ ω, h (X y t ω) ∂P ∂μ = ∫⁻ y, h y ∂μ := by
  have hXm : ∀ y, Measurable (X y t) := fun y => hjoint.comp measurable_prodMk_left
  set κ : E d → Measure (E d) := fun y => P.map (X y t) with hκdef
  have hκ : Measurable κ := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have hS : MeasurableSet {p : E d × Ω | X p.1 t p.2 ∈ A} := hjoint hA
    have h1 : Measurable fun y => P (Prod.mk y ⁻¹' {p : E d × Ω | X p.1 t p.2 ∈ A}) :=
      measurable_measure_prodMk_left hS
    have h2 : (fun y => κ y A) = fun y => P (Prod.mk y ⁻¹' {p : E d × Ω | X p.1 t p.2 ∈ A}) := by
      funext y
      simp only [hκdef]
      rw [Measure.map_apply (hXm y) hA]
      rfl
    rw [h2]; exact h1
  have hbind : μ.bind κ = μ := by
    ext A hA
    rw [Measure.bind_apply hA hκ.aemeasurable]
    simp only [hκdef]
    simp_rw [Measure.map_apply (hXm _) hA]
    exact hμ t A hA
  calc ∫⁻ y, ∫⁻ ω, h (X y t ω) ∂P ∂μ = ∫⁻ y, ∫⁻ z, h z ∂(κ y) ∂μ := by
        refine lintegral_congr fun y => ?_
        simp only [hκdef]
        rw [lintegral_map hh (hXm y)]
    _ = ∫⁻ z, h z ∂(μ.bind κ) := (Measure.lintegral_bind hκ.aemeasurable hh.aemeasurable).symm
    _ = ∫⁻ y, h y ∂μ := by rw [hbind]

end GPhNGIDiffusion.OccupationCLT.IM4


open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.EE

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

lemma X_meas (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsDiffusion M P B X) (x : E d) (t : ℝ≥0) : Measurable (X x t) :=
  (solution_adapted M.g M.Cop.toNNReal (drift_lipschitz M).1 M.σ B hX.2.1.1 X hX.2.2 x).2.1 t

lemma sg_meas (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsDiffusion M P B X) (φ : E d → ℝ) (hφ : Measurable φ) (hb : ∀ y, |φ y| ≤ 1)
    (t : ℝ≥0) : Measurable (semigroup P X t φ) :=
  (markov_property M P B X hX φ hφ ⟨1, hb⟩ 0 0 t (fun _ => 1) measurable_const
    ⟨1, fun _ => by simp⟩).1

/-- Semigroup property `P_{t+s} φ = P_t (P_s φ)`. -/
lemma sg_add (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsDiffusion M P B X) (φ : E d → ℝ) (hφ : Measurable φ) (hb : ∀ y, |φ y| ≤ 1)
    (x : E d) (t s : ℝ≥0) :
    semigroup P X (t + s) φ x = semigroup P X t (semigroup P X s φ) x := by
  have h := (markov_property M P B X hX φ hφ ⟨1, hb⟩ x t s (fun _ => 1) measurable_const
    ⟨1, fun _ => by simp⟩).2
  simp only [one_mul] at h
  exact h

lemma sg_bound (P : Measure Ω) [IsProbabilityMeasure P] (X : E d → ℝ≥0 → Ω → E d)
    (φ : E d → ℝ) (hb : ∀ y, |φ y| ≤ 1) (t : ℝ≥0) (x : E d) : |semigroup P X t φ x| ≤ 1 := by
  unfold semigroup
  have := norm_integral_le_of_norm_le_const (μ := P) (f := fun ω => φ (X x t ω)) (C := 1)
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb _)
  simpa [Real.norm_eq_abs] using this

lemma sg_smul (P : Measure Ω) (X : E d → ℝ≥0 → Ω → E d) (φ : E d → ℝ) (K : ℝ) (t : ℝ≥0)
    (x : E d) : semigroup P X t (fun y => K * φ y) x = K * semigroup P X t φ x := by
  unfold semigroup; rw [integral_const_mul]

/-- Invariance at the level of bounded functions: `∫ P_t φ dμ = ∫ φ dμ`. -/
lemma inv_integral (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d)
    (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X) (μ : Measure (E d))
    [IsProbabilityMeasure μ] (hμ : IsInvariant P X μ) (φ : E d → ℝ) (hφ : Measurable φ)
    (hb : ∀ y, |φ y| ≤ 1) (t : ℝ≥0) :
    ∫ y, semigroup P X t φ y ∂μ = ∫ y, φ y ∂μ := by
  have hP : IsProbabilityMeasure P := hX.1
  have hXm : ∀ y s, Measurable (X y s) := fun y s => X_meas M P B X hX y s
  have hj := IM4.joint_meas M B X hX.2.2 hXm t
  set ψ : E d → ℝ := fun y => φ y + 1 with hψ
  have hψ0 : ∀ y, 0 ≤ ψ y := fun y => by have := (abs_le.1 (hb y)).1; simp only [hψ]; linarith
  have hψm : Measurable ψ := hφ.add measurable_const
  have hψb : ∀ y, ψ y ≤ 2 := fun y => by have := (abs_le.1 (hb y)).2; simp only [hψ]; linarith
  have hinv := IM4.invariant_lintegral P X t hj μ hμ (fun y => ENNReal.ofReal (ψ y))
    (ENNReal.measurable_ofReal.comp hψm)
  have hint : ∀ y, Integrable (fun ω => ψ (X y t ω)) P := fun y =>
    Integrable.of_bound (hψm.comp (hXm y t)).aestronglyMeasurable 2
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hψ0 _)]; exact hψb _)
  have hinner : ∀ y, ∫⁻ ω, ENNReal.ofReal (ψ (X y t ω)) ∂P =
      ENNReal.ofReal (semigroup P X t ψ y) := fun y =>
    (ofReal_integral_eq_lintegral_ofReal (hint y) (Eventually.of_forall fun ω => hψ0 _)).symm
  simp_rw [hinner] at hinv
  have hSψ : ∀ y, semigroup P X t ψ y = semigroup P X t φ y + 1 := by
    intro y; unfold semigroup
    have hφi : Integrable (fun ω => φ (X y t ω)) P := by
      have := (hint y).sub (integrable_const (1 : ℝ))
      refine this.congr (Eventually.of_forall fun ω => ?_)
      simp [hψ]
    simp only [hψ]; rw [integral_add hφi (integrable_const 1)]; simp
  have hSm := sg_meas M P B X hX φ hφ hb t
  have hSb := sg_bound P X φ hb t
  have hSψ0 : ∀ y, 0 ≤ semigroup P X t ψ y := fun y => by
    rw [hSψ]; have := (abs_le.1 (hSb y)).1; linarith
  have hiS : Integrable (fun y => semigroup P X t ψ y) μ :=
    Integrable.of_bound (by
      have : Measurable (fun y => semigroup P X t ψ y) := by
        simp_rw [hSψ]; exact hSm.add measurable_const
      exact this.aestronglyMeasurable) 2
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hSψ0 y), hSψ]
        have := (abs_le.1 (hSb y)).2; linarith)
  have hiψ : Integrable ψ μ := Integrable.of_bound hψm.aestronglyMeasurable 2
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hψ0 y)]; exact hψb y)
  rw [← ofReal_integral_eq_lintegral_ofReal hiS (Eventually.of_forall hSψ0),
    ← ofReal_integral_eq_lintegral_ofReal hiψ (Eventually.of_forall hψ0)] at hinv
  have heq := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hSψ0) (integral_nonneg hψ0)).1 hinv
  have hφμ : Integrable φ μ := Integrable.of_bound hφ.aestronglyMeasurable 1
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hb y)
  have hSμ : Integrable (semigroup P X t φ) μ := Integrable.of_bound hSm.aestronglyMeasurable 1
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hSb y)
  simp_rw [hSψ] at heq
  simp only [hψ] at heq
  rw [integral_add hSμ (integrable_const 1), integral_add hφμ (integrable_const 1)] at heq
  linarith

end GPhNGIDiffusion.OccupationCLT.EE


open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.L32

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The flow is jointly continuous in `(x, t)`. -/
lemma flow_cont2 (M : Model d) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hsol : IsSolution M.g M.σ B X) (ω : Ω) :
    Continuous (fun p : E d × ℝ≥0 => X p.1 p.2 ω) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨y, s⟩
  have hopen : IsOpen ((Set.univ : Set (E d)) ×ˢ Set.Iio (s + 1)) := isOpen_univ.prod isOpen_Iio
  have hmem : (y, s) ∈ (Set.univ : Set (E d)) ×ˢ Set.Iio (s + 1) :=
    Set.mk_mem_prod trivial (lt_add_one s)
  refine ContinuousOn.continuousAt ?_ (hopen.mem_nhds hmem)
  refine continuousOn_prod_of_continuousOn_lipschitzOnWith (fun p : E d × ℝ≥0 => X p.1 p.2 ω)
    (Real.exp (M.Cop * (s + 1))).toNNReal (fun a _ => ((hsol a ω).1).continuousOn) ?_
  intro b hb
  refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun x z => ?_)
  have := IM4.flow_lip M B X hsol x z ω b b.2
  rw [Real.toNNReal_coe] at this
  simp only
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.exp_pos _).le]
  have hb' : (b : ℝ) ≤ (s : ℝ) + 1 := by
    have : b < s + 1 := hb
    exact_mod_cast this.le
  have hexp : Real.exp (M.Cop * b) ≤ Real.exp (M.Cop * (s + 1)) := by
    apply Real.exp_le_exp.2
    have := IM4.Cop_nonneg M
    push_cast
    nlinarith
  calc ‖X x b ω - X z b ω‖ ≤ ‖x - z‖ * Real.exp (M.Cop * b) := this
    _ ≤ ‖x - z‖ * Real.exp (M.Cop * (s + 1)) :=
        mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
    _ = Real.exp (M.Cop * ↑(s + 1)) * ‖x - z‖ := by push_cast; ring

/-- Joint measurability of `(x, t, ω) ↦ X^x_t(ω)`. -/
lemma joint_meas2 (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d)
    (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X) :
    Measurable (fun p : (E d × ℝ≥0) × Ω => X p.1.1 p.1.2 p.2) := by
  have h := measurable_uncurry_of_continuous_of_measurable
    (u := fun (q : E d × ℝ≥0) (ω : Ω) => X q.1 q.2 ω)
    (fun ω => flow_cont2 M B X hX.2.2 ω) (fun q => EE.X_meas M P B X hX q.1 q.2)
  exact h

/-- Joint measurability of `(x, t, ω) ↦ X^x_{t⁺}(ω)` with real time. -/
lemma joint_meas3 (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d)
    (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X) :
    Measurable (fun p : (E d × ℝ) × Ω => X p.1.1 p.1.2.toNNReal p.2) := by
  have h := joint_meas2 M P B X hX
  have hm : Measurable (fun p : (E d × ℝ) × Ω => ((p.1.1, p.1.2.toNNReal), p.2)) := by
    refine Measurable.prodMk (Measurable.prodMk ?_ ?_) measurable_snd
    · exact measurable_fst.fst
    · exact measurable_real_toNNReal.comp measurable_fst.snd
  exact h.comp hm

/-- `(y, s) ↦ P_{s⁺} h(y)` is strongly measurable. -/
lemma sg_joint_sm (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d)
    (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X) (h : E d → ℝ) (hh : Measurable h) :
    StronglyMeasurable (fun q : E d × ℝ => semigroup P X q.2.toNNReal h q.1) := by
  have hP : IsProbabilityMeasure P := hX.1
  have hF : StronglyMeasurable (fun p : (E d × ℝ) × Ω => h (X p.1.1 p.1.2.toNNReal p.2)) :=
    (hh.comp (joint_meas3 M P B X hX)).stronglyMeasurable
  exact hF.integral_prod_right'

/-- Exponential decay bound in real time. -/
lemma decay (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d)
    (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ μ : Measure (E d), IsProbabilityMeasure μ →
      IsInvariant P X μ → ∀ (h : E d → ℝ), Measurable h → ∀ K : ℝ, (∀ y, |h y| ≤ K) →
      ∀ (y : E d) (s : ℝ), 0 ≤ s →
        |semigroup P X s.toNNReal h y - ∫ z, h z ∂μ| ≤
          C * K * (1 + ‖y‖ ^ 2) * Real.exp (-(c * s)) := by
  obtain ⟨C, c, hC, hc, H⟩ := exp_ergodicity M P B X hX
  refine ⟨C, c, hC, hc, fun μ hμp hμ h hh K hK y s hs => ?_⟩
  have := H μ hμp hμ h hh K hK y s.toNNReal
  rwa [Real.coe_toNNReal _ hs] at this

/-- Second moment of `X^x_t` is integrable. -/
lemma sq_integrable (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d)
    (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X) (x : E d) (t : ℝ≥0) :
    Integrable (fun ω => ‖X x t ω‖ ^ 2) P := by
  obtain ⟨V, hV, a, A, Bc, Cg, c₁, ha, hc₁, hbd, -, hmom⟩ := lemma_A_1_moments M P B X hX
  obtain ⟨k₁, -, -, hEV, -⟩ := hmom 1 le_rfl
  have hi := (hEV x t).1
  simp only [pow_one] at hi
  have hXm := EE.X_meas M P B X hX x t
  refine (hi.div_const a).mono' ((continuous_norm.pow 2).measurable.comp hXm).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), le_div_iff₀ ha]
  have := (hbd (X x t ω)).1
  linarith

end GPhNGIDiffusion.OccupationCLT.L32


open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.L32

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

lemma shift_int (F : ℝ → ℝ) (t : ℝ) : ∫ s in Ioi 0, F (t + s) = ∫ s in Ioi t, F s := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  conv_rhs => rw [← integral_add_right_eq_self _ t]
  congr 1; funext s
  simp only [Set.indicator_apply, Set.mem_Ioi, lt_add_iff_pos_left, add_comm t s]

lemma exp_int (l : ℝ) (hl : 0 < l) (a : ℝ) :
    ∫ t in Ioi a, Real.exp (-(l * t)) = Real.exp (-(l * a)) / l := by
  have := integral_exp_mul_Ioi (neg_lt_zero.2 hl) a
  simp only [neg_mul] at this
  rw [this, neg_div_neg_eq]

lemma exp_intOn (l : ℝ) (hl : 0 < l) (a : ℝ) :
    IntegrableOn (fun t => Real.exp (-(l * t))) (Ioi a) := by
  have := exp_neg_integrableOn_Ioi a hl
  simpa only [neg_mul] using this

/-- The Laplace transform of a primitive: `l ∫₀^∞ e^{-lt} ∫₀ᵗ g = ∫₀^∞ e^{-lt} g(t)`. -/
lemma laplace_primitive (g : ℝ → ℝ) (hgm : Measurable g) (hg : IntegrableOn g (Ioi 0))
    (l : ℝ) (hl : 0 < l) :
    l * ∫ t in Ioi (0:ℝ), Real.exp (-(l * t)) * ∫ s in (0:ℝ)..t, g s =
      ∫ t in Ioi (0:ℝ), Real.exp (-(l * t)) * g t := by
  set F : ℝ → ℝ → ℝ := fun t s => if s ≤ t then Real.exp (-(l * t)) * g s else 0 with hF
  have hEl := exp_intOn l hl 0
  have hFm : Measurable (Function.uncurry F) := by
    refine Measurable.ite (measurableSet_le measurable_snd measurable_fst) ?_ measurable_const
    exact ((measurable_fst.const_mul l).neg.exp).mul (hgm.comp measurable_snd)
  have hFi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))) := by
    refine Integrable.mono' (hEl.mul_prod hg.norm) hFm.aestronglyMeasurable
      (Eventually.of_forall ?_)
    rintro ⟨t, s⟩
    simp only [Function.uncurry_apply_pair, hF]
    split_ifs
    · rw [norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _)]
    · simp only [norm_zero]; positivity
  have hin1 : ∀ t ∈ Ioi (0:ℝ), ∫ s in Ioi (0:ℝ), F t s =
      Real.exp (-(l * t)) * ∫ s in (0:ℝ)..t, g s := by
    intro t ht
    have e : (fun s => F t s) = (Iic t).indicator (fun s => Real.exp (-(l * t)) * g s) := by
      funext s; simp only [hF, Set.indicator_apply, Set.mem_Iic]
    rw [e, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, integral_const_mul,
      intervalIntegral.integral_of_le (le_of_lt ht)]
  have hin2 : ∀ s ∈ Ioi (0:ℝ), ∫ t in Ioi (0:ℝ), F t s = g s * (Real.exp (-(l * s)) / l) := by
    intro s hs
    have e : (fun t => F t s) = (Ici s).indicator (fun t => Real.exp (-(l * t)) * g s) := by
      funext t; simp only [hF, Set.indicator_apply, Set.mem_Ici]
    rw [e, setIntegral_indicator measurableSet_Ici,
      Set.inter_eq_right.2 (Ici_subset_Ioi.2 hs), integral_Ici_eq_integral_Ioi,
      integral_mul_const, exp_int l hl s, mul_comm]
  have hswap := integral_integral_swap hFi
  rw [setIntegral_congr_fun measurableSet_Ioi hin1] at hswap
  rw [setIntegral_congr_fun measurableSet_Ioi hin2] at hswap
  rw [hswap, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
  field_simp

theorem lemma_3_2_proof (M : Model d) (P : Measure Ω)
    (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X)
    (μ : Measure (E d)) [IsProbabilityMeasure μ] (hμ : IsInvariant P X μ)
    (h : E d → ℝ) (hh : Measurable h) (hb : ∃ K : ℝ, ∀ y, |h y| ≤ K) :
    (∀ x : E d,
      IntegrableOn (fun t : ℝ => semigroup P X t.toNNReal h x - ∫ y, h y ∂μ) (Set.Ioi 0)) ∧
    (∀ (x : E d) (t : ℝ≥0),
      Integrable (fun ω => steinSol P X μ h (X x t ω)) P ∧
      semigroup P X t (steinSol P X μ h) x - steinSol P X μ h x
        = ∫ s in (0 : ℝ)..(t : ℝ), (semigroup P X s.toNNReal h x - ∫ y, h y ∂μ)) ∧
    (∀ l : ℝ, 0 < l → ∀ x : E d,
      IntegrableOn (fun t : ℝ => Real.exp (-(l * t)) *
          semigroup P X t.toNNReal (fun y => l * steinSol P X μ h y - h y + ∫ z, h z ∂μ) x)
        (Set.Ioi 0) ∧
      steinSol P X μ h x
        = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(l * t)) *
            semigroup P X t.toNNReal (fun y => l * steinSol P X μ h y - h y + ∫ z, h z ∂μ) x) := by
  have hP : IsProbabilityMeasure P := hX.1
  obtain ⟨K, hK⟩ := hb
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hK 0)
  obtain ⟨C, c, hC, hc, Hdec⟩ := decay M P B X hX
  have hdec := Hdec μ inferInstance hμ h hh K hK
  set m := ∫ y, h y ∂μ with hm
  have hmK : |m| ≤ K := by
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := h) (C := K)
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hK y)
    simpa [Real.norm_eq_abs] using this
  set G : E d → ℝ → ℝ := fun y s => semigroup P X s.toNNReal h y - m with hG
  have hXm : ∀ y s, Measurable (X y s) := fun y s => EE.X_meas M P B X hX y s
  have hsgb : ∀ (s : ℝ≥0) y, |semigroup P X s h y| ≤ K := by
    intro s y
    unfold semigroup
    have := norm_integral_le_of_norm_le_const (μ := P) (f := fun ω => h (X y s ω)) (C := K)
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hK _)
    simpa [Real.norm_eq_abs] using this
  have hGb : ∀ y s, |G y s| ≤ 2 * K := by
    intro y s
    have := hsgb s.toNNReal y
    calc |G y s| ≤ |semigroup P X s.toNNReal h y| + |m| := abs_sub _ _
      _ ≤ 2 * K := by linarith
  have hdec' : ∀ y s, |G y s| ≤ C * K * (1 + ‖y‖ ^ 2) * Real.exp (-(c * s)) := by
    intro y s
    rcases le_or_gt 0 s with hs | hs
    · exact hdec y s hs
    · have e : G y s = G y 0 := by
        simp only [hG, Real.toNNReal_of_nonpos hs.le, Real.toNNReal_zero]
      rw [e]
      have h0 := hdec y 0 le_rfl
      simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at h0
      refine h0.trans (le_mul_of_one_le_right (by positivity) ?_)
      exact Real.one_le_exp (by nlinarith)
  have hGsm : StronglyMeasurable (fun q : E d × ℝ => G q.1 q.2) :=
    (sg_joint_sm M P B X hX h hh).sub stronglyMeasurable_const
  have hGm : ∀ y, Measurable (G y) := fun y =>
    hGsm.measurable.comp (measurable_const.prodMk measurable_id)
  have hEi := exp_intOn c hc 0
  -- (1)
  have h1 : ∀ y, IntegrableOn (G y) (Ioi 0) := by
    intro y
    refine Integrable.mono' (hEi.const_mul (C * K * (1 + ‖y‖ ^ 2))) (hGm y).aestronglyMeasurable
      (Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs]; exact hdec' y s
  -- bound and measurability of `f`
  have hEint : ∫ s in Ioi (0:ℝ), Real.exp (-(c * s)) = 1 / c := by
    rw [exp_int c hc 0]; simp
  have hfb : ∀ y, |steinSol P X μ h y| ≤ C * K / c * (1 + ‖y‖ ^ 2) := by
    intro y
    have e : steinSol P X μ h y = -∫ s in Ioi (0:ℝ), G y s := rfl
    rw [e, abs_neg]
    have := norm_integral_le_of_norm_le (hEi.const_mul (C * K * (1 + ‖y‖ ^ 2)))
      (Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hdec' y s)
    rw [Real.norm_eq_abs, integral_const_mul, hEint] at this
    calc _ ≤ _ := this
      _ = C * K / c * (1 + ‖y‖ ^ 2) := by field_simp
  have hfm : Measurable (steinSol P X μ h) := by
    have hs : StronglyMeasurable (fun y => ∫ s, G y s ∂(volume.restrict (Ioi (0:ℝ)))) :=
      hGsm.integral_prod_right'
    have e : steinSol P X μ h = fun y => -∫ s, G y s ∂(volume.restrict (Ioi (0:ℝ))) := rfl
    rw [e]; exact hs.measurable.neg
  have hfX : ∀ (x : E d) (t : ℝ≥0), Integrable (fun ω => steinSol P X μ h (X x t ω)) P := by
    intro x t
    refine Integrable.mono'
      (((integrable_const 1).add (sq_integrable M P B X hX x t)).const_mul (C * K / c))
      (hfm.comp (hXm x t)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]; exact hfb _
  -- Markov property for the inner integral
  have hinner : ∀ (x : E d) (t : ℝ≥0) (s : ℝ), 0 ≤ s →
      ∫ ω, G (X x t ω) s ∂P = G x (t + s) := by
    intro x t s hs
    have hmk := markov_property M P B X hX h hh ⟨K, hK⟩ x t s.toNNReal (fun _ => 1)
      measurable_const ⟨1, fun _ => by simp⟩
    simp only [one_mul] at hmk
    have hint : Integrable (fun ω => semigroup P X s.toNNReal h (X x t ω)) P :=
      Integrable.of_bound (hmk.1.comp (hXm x t)).aestronglyMeasurable K
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hsgb _ _)
    have e1 : ((t : ℝ) + s).toNNReal = t + s.toNNReal := by
      rw [Real.toNNReal_add (NNReal.coe_nonneg t) hs, Real.toNNReal_coe]
    simp only [hG, e1]
    rw [integral_sub hint (integrable_const m), integral_const, ← hmk.2]
    simp [semigroup]
  have hPt : ∀ (x : E d) (t : ℝ≥0), semigroup P X t (steinSol P X μ h) x =
      -∫ s in Ioi (0:ℝ), G x (t + s) := by
    intro x t
    have hint2 : Integrable (Function.uncurry fun ω s => G (X x t ω) s)
        (P.prod (volume.restrict (Ioi (0:ℝ)))) := by
      refine Integrable.mono'
        ((((integrable_const 1).add (sq_integrable M P B X hX x t)).mul_prod hEi).const_mul
          (C * K)) ?_ (Eventually.of_forall ?_)
      · exact (hGsm.comp_measurable ((hXm x t).prodMap measurable_id)).aestronglyMeasurable
      · rintro ⟨ω, s⟩
        simp only [Function.uncurry_apply_pair, Pi.add_apply]
        rw [Real.norm_eq_abs]
        refine (hdec' _ _).trans (le_of_eq ?_)
        ring
    show ∫ ω, (-∫ s in Ioi (0:ℝ), G (X x t ω) s) ∂P = _
    rw [integral_neg, integral_integral_swap hint2]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi (fun s hs => hinner x t s (le_of_lt hs))
  -- (2)
  have h2 : ∀ (x : E d) (t : ℝ≥0), Integrable (fun ω => steinSol P X μ h (X x t ω)) P ∧
      semigroup P X t (steinSol P X μ h) x - steinSol P X μ h x
        = ∫ s in (0 : ℝ)..(t : ℝ), G x s := by
    intro x t
    refine ⟨hfX x t, ?_⟩
    rw [hPt x t, shift_int (G x) t]
    have e : steinSol P X μ h x = -∫ s in Ioi (0:ℝ), G x s := rfl
    rw [e, ← intervalIntegral.integral_Ioi_sub_Ioi (h1 x) (NNReal.coe_nonneg t)]
    ring
  refine ⟨h1, h2, fun l hl x => ?_⟩
  -- (3)
  set f := steinSol P X μ h with hf
  set Φ : ℝ → ℝ := fun t => ∫ s in (0:ℝ)..t, G x s with hΦ
  have hφ : ∀ t : ℝ, 0 ≤ t → semigroup P X t.toNNReal (fun y => l * f y - h y + m) x =
      l * f x + l * Φ t - G x t := by
    intro t ht
    have hft := h2 x t.toNNReal
    rw [Real.coe_toNNReal _ ht] at hft
    have hhi : Integrable (fun ω => h (X x t.toNNReal ω)) P := Integrable.of_bound
      (hh.comp (hXm _ _)).aestronglyMeasurable K
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hK _)
    have e2 : ∫ ω, f (X x t.toNNReal ω) ∂P = f x + Φ t := by
      have := hft.2; unfold semigroup at this; simp only [hΦ]; linarith
    unfold semigroup
    show ∫ ω, (l * f (X x t.toNNReal ω) - h (X x t.toNNReal ω) + m) ∂P = _
    have hi1 : Integrable (fun ω => l * f (X x t.toNNReal ω) - h (X x t.toNNReal ω)) P :=
      ((hfX x _).const_mul l).sub hhi
    rw [integral_add hi1 (integrable_const m),
      integral_sub ((hfX x _).const_mul l) hhi, integral_const_mul, integral_const, e2]
    simp only [hG, semigroup, probReal_univ, smul_eq_mul, one_mul]
    ring
  have hEl := exp_intOn l hl 0
  set I := ∫ s in Ioi (0:ℝ), |G x s| with hI
  have hΦb : ∀ t, 0 ≤ t → |Φ t| ≤ I := by
    intro t ht
    simp only [hΦ]
    rw [intervalIntegral.integral_of_le ht]
    refine (abs_integral_le_integral_abs).trans ?_
    exact setIntegral_mono_set (h1 x).abs (Eventually.of_forall fun s => abs_nonneg _)
      (Ioc_subset_Ioi_self.eventuallyLE)
  have hGii : ∀ a b, IntervalIntegrable (G x) volume a b := by
    intro a b
    refine (intervalIntegrable_iff).2 (Measure.integrableOn_of_bounded ?_
      (hGm x).aestronglyMeasurable (M := 2 * K) (Eventually.of_forall fun s => ?_))
    · rw [Set.uIoc]; exact measure_Ioc_lt_top.ne
    · rw [Real.norm_eq_abs]; exact hGb x s
  have hΦc : Continuous Φ := intervalIntegral.continuous_primitive hGii 0
  have hIA : IntegrableOn (fun t => f x * (l * Real.exp (-(l * t)))) (Ioi 0) :=
    (hEl.const_mul l).const_mul (f x)
  have hIB : IntegrableOn (fun t => l * (Real.exp (-(l * t)) * Φ t)) (Ioi 0) := by
    refine Integrable.const_mul ?_ l
    refine Integrable.mono' (hEl.const_mul I)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul hΦc).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    rw [norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _), Real.norm_eq_abs,
      mul_comm I]
    exact mul_le_mul_of_nonneg_left (hΦb t (le_of_lt ht)) (Real.exp_pos _).le
  have hID : IntegrableOn (fun t => Real.exp (-(l * t)) * G x t) (Ioi 0) := by
    refine Integrable.mono' (hEl.const_mul (2 * K))
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable).mul (hGm x)).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _), Real.norm_eq_abs,
      mul_comm (2 * K)]
    exact mul_le_mul_of_nonneg_left (hGb x t) (Real.exp_pos _).le
  have heq : EqOn (fun t : ℝ => Real.exp (-(l * t)) *
      semigroup P X t.toNNReal (fun y => l * f y - h y + m) x)
      (fun t => f x * (l * Real.exp (-(l * t))) + l * (Real.exp (-(l * t)) * Φ t) -
        Real.exp (-(l * t)) * G x t) (Ioi 0) := by
    intro t ht
    simp only
    rw [hφ t (le_of_lt ht)]
    ring
  have hIAB : IntegrableOn (fun t => f x * (l * Real.exp (-(l * t))) +
      l * (Real.exp (-(l * t)) * Φ t)) (Ioi 0) := hIA.add hIB
  refine ⟨(hIAB.sub hID).congr_fun heq.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_sub hIAB hID,
    integral_add hIA hIB, integral_const_mul, integral_const_mul, integral_const_mul,
    exp_int l hl 0]
  have hlap := laplace_primitive (G x) (hGm x) (h1 x) l hl
  simp only [hΦ] at hlap ⊢
  rw [hlap]
  field_simp
  simp

end GPhNGIDiffusion.OccupationCLT.L32

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace GPhNGIDiffusion.OccupationCLT
end GPhNGIDiffusion.OccupationCLT
open GPhNGIDiffusion.OccupationCLT

theorem solution {d : ℕ} (M : Model d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X)
    (μ : Measure (E d)) [IsProbabilityMeasure μ] (hμ : IsInvariant P X μ)
    (h : E d → ℝ) (hh : Measurable h) (hb : ∃ K : ℝ, ∀ y, |h y| ≤ K) :
    (∀ x : E d,
      IntegrableOn (fun t : ℝ => semigroup P X t.toNNReal h x - ∫ y, h y ∂μ) (Set.Ioi 0)) ∧
    (∀ (x : E d) (t : ℝ≥0),
      Integrable (fun ω => steinSol P X μ h (X x t ω)) P ∧
      semigroup P X t (steinSol P X μ h) x - steinSol P X μ h x
        = ∫ s in (0 : ℝ)..(t : ℝ), (semigroup P X s.toNNReal h x - ∫ y, h y ∂μ)) ∧
    (∀ l : ℝ, 0 < l → ∀ x : E d,
      IntegrableOn (fun t : ℝ => Real.exp (-(l * t)) *
          semigroup P X t.toNNReal (fun y => l * steinSol P X μ h y - h y + ∫ z, h z ∂μ) x)
        (Set.Ioi 0) ∧
      steinSol P X μ h x
        = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(l * t)) *
            semigroup P X t.toNNReal (fun y => l * steinSol P X μ h y - h y + ∫ z, h z ∂μ) x) :=
  GPhNGIDiffusion.OccupationCLT.L32.lemma_3_2_proof M P B X hX μ hμ h hh hb

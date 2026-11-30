-- Prove2me | solution 1 for EthierKurtz.tid_fdd_unique_of_shifted_one_dim_unique
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T13:14:24.727131+00:00
-- url     : https://prove2.me/submissions/7a25e9ea-f3af-4a43-91a2-57ed42dcf0c0

import Definitions.hex_1b.hex_28.Def_EthierKurtz_diffusionOperator
import Definitions.hex_af.hex_6f.Def_EthierKurtz_SolvesTimeInhomogeneousDiffusion

open MeasureTheory Filter
open scoped NNReal ENNReal Topology ContDiff BoundedContinuousFunction

namespace EthierKurtz.FddAux

variable {d : ℕ}

lemma measurable_eval {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (τ : ℝ≥0) : Measurable (X τ) := by
  have : X τ = (fun z : ℝ≥0 × Ω => X z.1 z.2) ∘ (fun w => (τ, w)) := rfl
  rw [this]; exact hX.comp (measurable_const.prodMk measurable_id)

lemma measurable_prod_eval {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (s : Finset ℝ≥0)
    (H : ℝ≥0 → (EuclideanSpace ℝ (Fin d) →ᵇ ℝ)) :
    Measurable (fun w => ∏ τ ∈ s, H τ (X τ w)) := by
  apply Finset.measurable_prod
  intro τ _
  exact (H τ).continuous.measurable.comp (measurable_eval hX τ)

lemma abs_prod_le {Ω : Type*} (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (s : Finset ℝ≥0)
    (H : ℝ≥0 → (EuclideanSpace ℝ (Fin d) →ᵇ ℝ)) (w : Ω) :
    |∏ τ ∈ s, H τ (X τ w)| ≤ ∏ τ ∈ s, ‖H τ‖ := by
  rw [Finset.abs_prod]
  apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
  intro τ _
  exact (Real.norm_eq_abs _).symm ▸ (H τ).norm_coe_le_norm _

lemma integrable_prod {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (s : Finset ℝ≥0)
    (H : ℝ≥0 → (EuclideanSpace ℝ (Fin d) →ᵇ ℝ)) :
    Integrable (fun w => ∏ τ ∈ s, H τ (X τ w)) P := by
  refine Integrable.of_bound (C := ∏ τ ∈ s, ‖H τ‖)
    (measurable_prod_eval hX s H).aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs]; exact abs_prod_le X s H w


lemma shift_inner {Ω : Type*}
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (r s0 t0 : ℝ≥0) (hst : s0 ≤ t0) (w : Ω) :
    (∫ u in (s0 : ℝ)..(t0 : ℝ),
      diffusionOperator (fun x => (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) => a (r + z.1, z.2))
          (u.toNNReal, x))
        (fun x => (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) => b (r + z.1, z.2)) (u.toNNReal, x))
        f ((fun u w => X (r + u) w) u.toNNReal w)) =
    ∫ u in ((r + s0 : ℝ≥0) : ℝ)..((r + t0 : ℝ≥0) : ℝ),
      diffusionOperator (fun x => a (u.toNNReal, x)) (fun x => b (u.toNNReal, x)) f
        (X u.toNNReal w) := by
  rw [NNReal.coe_add, NNReal.coe_add, ← intervalIntegral.integral_comp_add_left]
  apply intervalIntegral.integral_congr
  intro u hu
  have hs0t0 : (s0 : ℝ) ≤ t0 := by exact_mod_cast hst
  rw [Set.uIcc_of_le hs0t0] at hu
  have hu0 : 0 ≤ u := le_trans s0.coe_nonneg hu.1
  have : ((r : ℝ) + u).toNNReal = r + u.toNNReal := by
    rw [Real.toNNReal_add r.coe_nonneg hu0, Real.toNNReal_coe]
  simp only [this]

lemma shift_solves {Ω : Type*} [MeasurableSpace Ω]
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (P : Measure Ω)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hX : SolvesTimeInhomogeneousDiffusion a b μ P X)
    (r : ℝ≥0) (s : Finset ℝ≥0) (hs : ∀ τ ∈ s, τ ≤ r)
    (H : ℝ≥0 → (EuclideanSpace ℝ (Fin d) →ᵇ ℝ)) (hH : ∀ τ x, 0 ≤ H τ x)
    (c : ℝ) (hc : 0 ≤ c) :
    SolvesTimeInhomogeneousDiffusion (fun z => a (r + z.1, z.2)) (fun z => b (r + z.1, z.2))
      (Measure.map (X r)
        (P.withDensity (fun w => ENNReal.ofReal (c⁻¹ * ∏ τ ∈ s, H τ (X τ w)))))
      (P.withDensity (fun w => ENNReal.ofReal (c⁻¹ * ∏ τ ∈ s, H τ (X τ w))))
      (fun u w => X (r + u) w) := by
  obtain ⟨hmeas, -, hmart⟩ := hX
  refine ⟨?_, ?_, ?_⟩
  · have : (fun z : ℝ≥0 × Ω => X (r + z.1) z.2) =
        (fun z : ℝ≥0 × Ω => X z.1 z.2) ∘ (fun z => (r + z.1, z.2)) := rfl
    rw [this]
    exact hmeas.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)
  · simp only [add_zero]
  · intro f hf hfc s0 t0 hst n rr hrr h
    have hdens : Measurable (fun w => ENNReal.ofReal (c⁻¹ * ∏ τ ∈ s, H τ (X τ w))) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_prod_eval hmeas s H))
    rw [integral_withDensity_eq_integral_toReal_smul hdens
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hk : ∀ w, 0 ≤ c⁻¹ * ∏ τ ∈ s, H τ (X τ w) := fun w =>
      mul_nonneg (inv_nonneg.mpr hc) (Finset.prod_nonneg fun τ _ => hH τ _)
    simp_rw [ENNReal.toReal_ofReal (hk _), smul_eq_mul]
    let e : Fin s.card ≃ s := s.equivFin.symm
    have key := hmart f hf hfc (r + s0) (r + t0) (add_le_add_right hst r) (n + s.card)
      (Fin.append (fun i => r + rr i) (fun j => (e j : ℝ≥0)))
      (by
        intro i
        refine Fin.addCases (fun i => ?_) (fun j => ?_) i
        · simp only [Fin.append_left]; exact add_le_add_right (hrr i) r
        · simp only [Fin.append_right]
          exact le_trans (hs _ (e j).2) (le_add_of_nonneg_right s0.2))
      (Fin.append h (fun j => H (e j)))
    simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right] at key
    have hprod : ∀ w, ∏ j : Fin s.card, H (e j) (X (e j) w) = ∏ τ ∈ s, H τ (X τ w) := by
      intro w
      rw [← Finset.prod_coe_sort s (fun τ => H τ (X τ w))]
      exact Equiv.prod_comp e (fun τ : s => H τ (X τ w))
    simp only [hprod] at key
    calc _ = ∫ w, c⁻¹ * ((f (X (r + t0) w) - f (X (r + s0) w) -
          ∫ u in ((r + s0 : ℝ≥0) : ℝ)..((r + t0 : ℝ≥0) : ℝ),
            diffusionOperator (fun x => a (u.toNNReal, x)) (fun x => b (u.toNNReal, x)) f
              (X u.toNNReal w)) *
          ((∏ i, h i (X (r + rr i) w)) * ∏ τ ∈ s, H τ (X τ w))) ∂P := by
          apply integral_congr_ae
          refine ae_of_all _ fun w => ?_
          simp only
          rw [shift_inner a b X f r s0 t0 hst w]
          ring
      _ = 0 := by rw [integral_const_mul, key, mul_zero]


/-- The integral of `ψ (X r) * k` where `k` is a nonnegative bounded product with zero mean. -/
lemma integral_mul_eq_zero_of_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (s : Finset ℝ≥0)
    (H : ℝ≥0 → (EuclideanSpace ℝ (Fin d) →ᵇ ℝ)) (hH : ∀ τ x, 0 ≤ H τ x)
    (h0 : ∫ w, ∏ τ ∈ s, H τ (X τ w) ∂P = 0) (g : Ω → ℝ) :
    ∫ w, g w * ∏ τ ∈ s, H τ (X τ w) ∂P = 0 := by
  have hae : (fun w => ∏ τ ∈ s, H τ (X τ w)) =ᵐ[P] 0 := by
    rw [← integral_eq_zero_iff_of_nonneg (fun w => Finset.prod_nonneg fun τ _ => hH τ _)
      (integrable_prod P hX s H)]
    exact h0
  apply integral_eq_zero_of_ae
  filter_upwards [hae] with w hw
  simp only [Pi.zero_apply] at hw ⊢
  rw [hw, mul_zero]

lemma prob_withDensity {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (k : Ω → ℝ) (hk : Measurable k) (hk0 : ∀ w, 0 ≤ k w)
    (hki : Integrable k P) (hc : 0 < ∫ w, k w ∂P) :
    IsProbabilityMeasure
      (P.withDensity (fun w => ENNReal.ofReal ((∫ w, k w ∂P)⁻¹ * k w))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hki.const_mul _)
      (ae_of_all _ fun w => mul_nonneg (inv_nonneg.mpr hc.le) (hk0 w)),
    integral_const_mul, inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one]

lemma integral_withDensity_prod {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (s : Finset ℝ≥0)
    (H : ℝ≥0 → (EuclideanSpace ℝ (Fin d) →ᵇ ℝ)) (hH : ∀ τ x, 0 ≤ H τ x)
    (c : ℝ) (hc : 0 ≤ c) (g : Ω → ℝ) :
    ∫ w, g w ∂(P.withDensity (fun w => ENNReal.ofReal (c⁻¹ * ∏ τ ∈ s, H τ (X τ w)))) =
      c⁻¹ * ∫ w, g w * ∏ τ ∈ s, H τ (X τ w) ∂P := by
  have hdens : Measurable (fun w => ENNReal.ofReal (c⁻¹ * ∏ τ ∈ s, H τ (X τ w))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_prod_eval hX s H))
  rw [integral_withDensity_eq_integral_toReal_smul hdens
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  congr 1; funext w
  rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hc)
    (Finset.prod_nonneg fun τ _ => hH τ _)), smul_eq_mul]
  ring


lemma lin_aux (ψ : EuclideanSpace ℝ (Fin d) →ᵇ ℝ) (s : Finset ℝ≥0) {r : ℝ≥0}
    (H : ℝ≥0 → (EuclideanSpace ℝ (Fin d) →ᵇ ℝ))
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (ρ : Measure Ω₀) [IsFiniteMeasure ρ]
    (Z : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d))
    (hZ : Measurable (fun z : ℝ≥0 × Ω₀ => Z z.1 z.2)) :
    ∫ w, (ψ + BoundedContinuousFunction.const (EuclideanSpace ℝ (Fin d)) ‖ψ‖) (Z r w) * ∏ τ ∈ s, H τ (Z τ w) ∂ρ =
      ∫ w, ψ (Z r w) * ∏ τ ∈ s, H τ (Z τ w) ∂ρ +
        ‖ψ‖ * ∫ w, ∏ τ ∈ s, H τ (Z τ w) ∂ρ := by
  rw [← integral_const_mul, ← integral_add]
  · congr 1; funext w
    simp only [BoundedContinuousFunction.coe_add, Pi.add_apply,
      BoundedContinuousFunction.const_apply]
    ring
  · refine Integrable.of_bound (C := ‖ψ‖ * ∏ τ ∈ s, ‖H τ‖) ?_ (ae_of_all _ fun w => ?_)
    · exact ((ψ.continuous.measurable.comp (measurable_eval hZ r)).mul
        (measurable_prod_eval hZ s H)).aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_mul (ψ.norm_coe_le_norm _)
        ((Real.norm_eq_abs _).symm ▸ abs_prod_le Z s H w) (norm_nonneg _)
        (norm_nonneg _)
  · exact (integrable_prod ρ hZ s H).const_mul _

/-- One-dimensional uniqueness for every time-shifted problem. -/
def ShiftedOneDimUnique
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ (r : ℝ≥0) (ν : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure ν →
      ∀ (Ω : Type) (m : MeasurableSpace Ω),
        letI : MeasurableSpace Ω := m
        ∀ P : Measure Ω, IsProbabilityMeasure P →
          ∀ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
            SolvesTimeInhomogeneousDiffusion (fun z => a (r + z.1, z.2))
              (fun z => b (r + z.1, z.2)) ν P X →
          ∀ (Ω' : Type) (m' : MeasurableSpace Ω'),
            letI : MeasurableSpace Ω' := m'
            ∀ Q : Measure Ω', IsProbabilityMeasure Q →
              ∀ Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d),
                SolvesTimeInhomogeneousDiffusion (fun z => a (r + z.1, z.2))
                  (fun z => b (r + z.1, z.2)) ν Q Y →
                ∀ t : ℝ≥0, Measure.map (X t) P = Measure.map (Y t) Q

lemma core
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h1 : ShiftedOneDimUnique a b)
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (hX : SolvesTimeInhomogeneousDiffusion a b μ P X)
    {Ω' : Type} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)) (hY : SolvesTimeInhomogeneousDiffusion a b μ Q Y)
    (T : Finset ℝ≥0) :
    ∀ H : ℝ≥0 → (EuclideanSpace ℝ (Fin d) →ᵇ ℝ), (∀ τ x, 0 ≤ H τ x) →
      ∫ w, ∏ τ ∈ T, H τ (X τ w) ∂P = ∫ w, ∏ τ ∈ T, H τ (Y τ w) ∂Q := by
  induction T using Finset.induction_on_max with
  | empty => intro H _; simp
  | insert A s hlt ih =>
    intro H hH
    have hAs : A ∉ s := fun h => lt_irrefl A (hlt A h)
    simp_rw [Finset.prod_insert hAs]
    -- the last time before `A`
    set r : ℝ≥0 := if hs : s.Nonempty then s.max' hs else 0 with hr_def
    have hrs : ∀ τ ∈ s, τ ≤ r := by
      intro τ hτ
      have hs : s.Nonempty := ⟨τ, hτ⟩
      simp only [hr_def, dif_pos hs]
      exact s.le_max' τ hτ
    have hrA : r ≤ A := by
      by_cases hs : s.Nonempty
      · simp only [hr_def, dif_pos hs]; exact (hlt _ (s.max'_mem hs)).le
      · simp only [hr_def, dif_neg hs]; exact zero_le
    have hXm := hX.1
    have hYm := hY.1
    set c := ∫ w, ∏ τ ∈ s, H τ (X τ w) ∂P with hc_def
    have hcQ : c = ∫ w, ∏ τ ∈ s, H τ (Y τ w) ∂Q := ih H hH
    have hc0 : 0 ≤ c := integral_nonneg fun w => Finset.prod_nonneg fun τ _ => hH τ _
    rcases hc0.lt_or_eq with hcpos | hczero
    swap
    · rw [integral_mul_eq_zero_of_integral_eq_zero P hXm s H hH hczero.symm,
        integral_mul_eq_zero_of_integral_eq_zero Q hYm s H hH (hcQ ▸ hczero.symm)]
    -- the weighted measures
    set P' := P.withDensity (fun w => ENNReal.ofReal (c⁻¹ * ∏ τ ∈ s, H τ (X τ w))) with hP'
    set Q' := Q.withDensity (fun w => ENNReal.ofReal (c⁻¹ * ∏ τ ∈ s, H τ (Y τ w))) with hQ'
    have hP'prob : IsProbabilityMeasure P' :=
      prob_withDensity P _ (measurable_prod_eval hXm s H)
        (fun w => Finset.prod_nonneg fun τ _ => hH τ _) (integrable_prod P hXm s H) hcpos
    have hQ'prob : IsProbabilityMeasure Q' := by
      have := prob_withDensity Q _ (measurable_prod_eval hYm s H)
        (fun w => Finset.prod_nonneg fun τ _ => hH τ _) (integrable_prod Q hYm s H)
        (hcQ ▸ hcpos)
      rw [← hcQ] at this; exact this
    have hXP := shift_solves a b μ P X hX r s hrs H hH c hc0
    have hYQ := shift_solves a b μ Q Y hY r s hrs H hH c hc0
    rw [← hP'] at hXP
    rw [← hQ'] at hYQ
    -- equality of the initial laws of the shifted processes
    have hXr := measurable_eval hXm r
    have hYr := measurable_eval hYm r
    have hmix : ∀ ψ : EuclideanSpace ℝ (Fin d) →ᵇ ℝ,
        ∫ w, ψ (X r w) * ∏ τ ∈ s, H τ (X τ w) ∂P =
          ∫ w, ψ (Y r w) * ∏ τ ∈ s, H τ (Y τ w) ∂Q := by
      intro ψ
      by_cases hs : s.Nonempty
      · have hrmem : r ∈ s := by simp only [hr_def, dif_pos hs]; exact s.max'_mem hs
        set ψ' : EuclideanSpace ℝ (Fin d) →ᵇ ℝ := ψ + BoundedContinuousFunction.const _ ‖ψ‖
        have hψ' : ∀ x, 0 ≤ ψ' x := by
          intro x
          simp only [ψ', BoundedContinuousFunction.coe_add, Pi.add_apply,
            BoundedContinuousFunction.const_apply]
          have := (Real.norm_eq_abs _).symm ▸ ψ.norm_coe_le_norm x
          linarith [neg_abs_le (ψ x)]
        set H' := Function.update H r (H r * ψ')
        have hH' : ∀ τ x, 0 ≤ H' τ x := by
          intro τ x
          by_cases hτ : τ = r
          · subst hτ; simp only [H', Function.update_self, BoundedContinuousFunction.coe_mul,
              Pi.mul_apply]
            exact mul_nonneg (hH _ x) (hψ' x)
          · simp only [H', Function.update_of_ne hτ]; exact hH τ x
        have hsplit : ∀ {Ω₀ : Type} (Z : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d)) (w : Ω₀),
            ∏ τ ∈ s, H' τ (Z τ w) = ψ' (Z r w) * ∏ τ ∈ s, H τ (Z τ w) := by
          intro Ω₀ Z w
          rw [← Finset.mul_prod_erase s _ hrmem, ← Finset.mul_prod_erase s _ hrmem]
          have : ∏ x ∈ s.erase r, H' x (Z x w) = ∏ x ∈ s.erase r, H x (Z x w) := by
            apply Finset.prod_congr rfl
            intro x hx
            simp only [H', Function.update_of_ne (Finset.ne_of_mem_erase hx)]
          rw [this]
          simp only [H', Function.update_self, BoundedContinuousFunction.coe_mul, Pi.mul_apply]
          ring
        have key := ih H' hH'
        simp only [hsplit] at key
        rw [lin_aux ψ s H P X hXm, lin_aux ψ s H Q Y hYm, ← hc_def, ← hcQ] at key
        linarith
      · have hsemp : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        have hr0 : r = 0 := by simp only [hr_def, dif_neg hs]
        simp only [hsemp, Finset.prod_empty, mul_one, hr0]
        rw [← integral_map (measurable_eval hXm 0).aemeasurable
            ψ.continuous.aestronglyMeasurable,
          ← integral_map (measurable_eval hYm 0).aemeasurable
            ψ.continuous.aestronglyMeasurable, hX.2.1, hY.2.1]
    have hν : Measure.map (X r) P' = Measure.map (Y r) Q' := by
      haveI : IsProbabilityMeasure (Measure.map (X r) P') :=
        Measure.isProbabilityMeasure_map hXr.aemeasurable
      haveI : IsProbabilityMeasure (Measure.map (Y r) Q') :=
        Measure.isProbabilityMeasure_map hYr.aemeasurable
      apply ext_of_forall_integral_eq_of_IsFiniteMeasure
      intro ψ
      rw [integral_map hXr.aemeasurable ψ.continuous.aestronglyMeasurable,
        integral_map hYr.aemeasurable ψ.continuous.aestronglyMeasurable, hP', hQ',
        integral_withDensity_prod P hXm s H hH c hc0,
        integral_withDensity_prod Q hYm s H hH c hc0, hmix ψ]
    rw [← hν] at hYQ
    have hlaw := h1 r (Measure.map (X r) P') (Measure.isProbabilityMeasure_map hXr.aemeasurable)
      Ω _ P' hP'prob _ hXP Ω' _ Q' hQ'prob _ hYQ (A - r)
    have hXA := measurable_eval hXm A
    have hYA := measurable_eval hYm A
    have hint : ∫ w, H A (X A w) ∂P' = ∫ w, H A (Y A w) ∂Q' := by
      rw [← integral_map hXA.aemeasurable (H A).continuous.aestronglyMeasurable,
        ← integral_map hYA.aemeasurable (H A).continuous.aestronglyMeasurable]
      have e1 : (fun w => X (r + (A - r)) w) = X A := by
        rw [add_tsub_cancel_of_le hrA]
      have e2 : (fun w => Y (r + (A - r)) w) = Y A := by
        rw [add_tsub_cancel_of_le hrA]
      rw [← e1, ← e2]
      rw [hlaw]
    rw [hP', hQ', integral_withDensity_prod P hXm s H hH c hc0,
      integral_withDensity_prod Q hYm s H hH c hc0] at hint
    have hcinv : c⁻¹ ≠ 0 := inv_ne_zero hcpos.ne'
    exact mul_left_cancel₀ hcinv hint


lemma fdd_eq
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h1 : ShiftedOneDimUnique a b)
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (hX : SolvesTimeInhomogeneousDiffusion a b μ P X)
    {Ω' : Type} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)) (hY : SolvesTimeInhomogeneousDiffusion a b μ Q Y)
    (n : ℕ) (t : Fin n → ℝ≥0) :
    Measure.map (fun w i => X (t i) w) P = Measure.map (fun w i => Y (t i) w) Q := by
  have hXm : Measurable (fun w i => X (t i) w) :=
    measurable_pi_lambda _ fun i => measurable_eval hX.1 (t i)
  have hYm : Measurable (fun w i => Y (t i) w) :=
    measurable_pi_lambda _ fun i => measurable_eval hY.1 (t i)
  -- products of nonnegative bounded continuous functions
  have key : ∀ f : Fin n → (EuclideanSpace ℝ (Fin d) →ᵇ ℝ≥0),
      ∫⁻ w, ∏ i, ((f i (X (t i) w) : ℝ≥0) : ℝ≥0∞) ∂P =
        ∫⁻ w, ∏ i, ((f i (Y (t i) w) : ℝ≥0) : ℝ≥0∞) ∂Q := by
    intro f
    let F : Fin n → (EuclideanSpace ℝ (Fin d) →ᵇ ℝ) := fun i =>
      ⟨⟨fun x => (f i x : ℝ), Continuous.comp' NNReal.continuous_coe (f i).continuous⟩,
        (f i).map_bounded'⟩
    have hF : ∀ i x, F i x = (f i x : ℝ) := fun _ _ => rfl
    let H : ℝ≥0 → (EuclideanSpace ℝ (Fin d) →ᵇ ℝ) := fun τ =>
      ∏ i ∈ Finset.univ.filter (fun i => t i = τ), F i
    have hH : ∀ τ x, 0 ≤ H τ x := by
      intro τ x
      simp only [H, BoundedContinuousFunction.coe_prod, Finset.prod_apply]
      exact Finset.prod_nonneg fun i _ => (f i x).2
    have hgroup : ∀ {Ω₀ : Type} (Z : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d)) (w : Ω₀),
        ∏ i, (f i (Z (t i) w) : ℝ) = ∏ τ ∈ Finset.univ.image t, H τ (Z τ w) := by
      intro Ω₀ Z w
      rw [← Finset.prod_fiberwise_of_maps_to (g := t) (t := Finset.univ.image t)
        (fun i _ => Finset.mem_image_of_mem t (Finset.mem_univ i))]
      apply Finset.prod_congr rfl
      intro τ _
      simp only [H, BoundedContinuousFunction.coe_prod, Finset.prod_apply]
      apply Finset.prod_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2, hF]
    have hcore := core a b h1 μ P X hX Q Y hY (Finset.univ.image t) H hH
    simp only [← hgroup] at hcore
    have hint : ∀ {Ω₀ : Type} [MeasurableSpace Ω₀] (ρ : Measure Ω₀) [IsFiniteMeasure ρ]
        (Z : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d)),
        Measurable (fun z : ℝ≥0 × Ω₀ => Z z.1 z.2) →
        ∫⁻ w, ∏ i, ((f i (Z (t i) w) : ℝ≥0) : ℝ≥0∞) ∂ρ =
          ENNReal.ofReal (∫ w, ∏ i, (f i (Z (t i) w) : ℝ) ∂ρ) := by
      intro Ω₀ _ ρ _ Z hZ
      simp_rw [← ENNReal.coe_finset_prod]
      rw [lintegral_coe_eq_integral]
      · simp only [NNReal.coe_prod]
      · simp only [NNReal.coe_prod]
        have := integrable_prod ρ hZ (Finset.univ.image t) H
        simp only [← hgroup] at this
        exact this
    rw [hint P X hX.1, hint Q Y hY.1, hcore]
  -- conclude with the product-measure extensionality lemma
  set μ1 := Measure.map (fun w i => X (t i) w) P
  set μ2 := Measure.map (fun w i => Y (t i) w) Q
  haveI : IsProbabilityMeasure μ1 := Measure.isProbabilityMeasure_map hXm.aemeasurable
  haveI : IsProbabilityMeasure μ2 := Measure.isProbabilityMeasure_map hYm.aemeasurable
  let pair : (Fin n → EuclideanSpace ℝ (Fin d)) →
      (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin 0 → EuclideanSpace ℝ (Fin d)) :=
    fun x => (x, fun _ => 0)
  have hpair : Measurable pair := measurable_id.prodMk measurable_const
  have h12 : μ1.map pair = μ2.map pair := by
    apply Measure.ext_of_lintegral_prod_mul_prod_boundedContinuousFunction
    intro f g
    have hmf : Measurable (fun x : Fin n → EuclideanSpace ℝ (Fin d) =>
        ((∏ i, f i (x i) : ℝ≥0) : ℝ≥0∞)) := by
      apply Measurable.coe_nnreal_ennreal
      exact Finset.measurable_prod _ fun i _ =>
        (f i).continuous.measurable.comp (measurable_pi_apply i)
    have hmfg : Measurable (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) ×
        (Fin 0 → EuclideanSpace ℝ (Fin d)) =>
        ((∏ i, f i (p.1 i) : ℝ≥0) : ℝ≥0∞) * ((∏ j, g j (p.2 j) : ℝ≥0) : ℝ≥0∞)) := by
      have hg : Measurable (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) ×
          (Fin 0 → EuclideanSpace ℝ (Fin d)) => ((∏ j, g j (p.2 j) : ℝ≥0) : ℝ≥0∞)) := by
        apply Measurable.coe_nnreal_ennreal
        exact Finset.measurable_prod _ fun j _ =>
          (g j).continuous.measurable.comp ((measurable_pi_apply j).comp measurable_snd)
      exact Measurable.mul (hmf.comp measurable_fst) hg
    rw [lintegral_map hmfg hpair, lintegral_map hmfg hpair]
    simp only [pair, Finset.univ_eq_empty, Finset.prod_empty, ENNReal.coe_one, mul_one]
    rw [lintegral_map hmf hXm, lintegral_map hmf hYm]
    simp only [ENNReal.coe_finset_prod]
    exact key f
  have hfst : ∀ ν : Measure (Fin n → EuclideanSpace ℝ (Fin d)),
      (ν.map pair).map Prod.fst = ν := by
    intro ν
    rw [Measure.map_map measurable_fst hpair]
    exact Measure.map_id
  rw [← hfst μ1, ← hfst μ2, h12]

end EthierKurtz.FddAux

open EthierKurtz.FddAux in
theorem solution (d : ℕ)
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h1 : ∀ (r : ℝ≥0) (ν : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure ν →
      ∀ (Ω : Type) (m : MeasurableSpace Ω),
        letI : MeasurableSpace Ω := m
        ∀ P : Measure Ω, IsProbabilityMeasure P →
          ∀ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
            EthierKurtz.SolvesTimeInhomogeneousDiffusion (fun z => a (r + z.1, z.2))
              (fun z => b (r + z.1, z.2)) ν P X →
          ∀ (Ω' : Type) (m' : MeasurableSpace Ω'),
            letI : MeasurableSpace Ω' := m'
            ∀ Q : Measure Ω', IsProbabilityMeasure Q →
              ∀ Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d),
                EthierKurtz.SolvesTimeInhomogeneousDiffusion (fun z => a (r + z.1, z.2))
                  (fun z => b (r + z.1, z.2)) ν Q Y →
                ∀ t : ℝ≥0, Measure.map (X t) P = Measure.map (Y t) Q)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ P : Measure Ω, IsProbabilityMeasure P →
        ∀ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
          EthierKurtz.SolvesTimeInhomogeneousDiffusion a b μ P X →
          ∀ (Ω' : Type) (m' : MeasurableSpace Ω'),
            letI : MeasurableSpace Ω' := m'
            ∀ Q : Measure Ω', IsProbabilityMeasure Q →
              ∀ Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d),
                EthierKurtz.SolvesTimeInhomogeneousDiffusion a b μ Q Y →
                ∀ (n : ℕ) (t : Fin n → ℝ≥0),
                  Measure.map (fun w i => X (t i) w) P =
                    Measure.map (fun w i => Y (t i) w) Q := by
  intro Ω m P hP X hX Ω' m' Q hQ Y hY n t
  exact fdd_eq a b h1 μ P X hX Q Y hY n t

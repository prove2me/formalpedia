-- Prove2me | solution 1 for StrategicNRM.lemma_1_i
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:18:08.39984+00:00
-- url     : https://prove2.me/submissions/b444be0f-ac77-45e9-9ac4-bbc2c0e6b3ea

import Mathlib
import Definitions.hex_6e.hex_0d.Def_StrategicNRM_Equilibrium

open MeasureTheory StrategicNRM
open scoped ENNReal NNReal

variable {n m : ℕ}

private lemma crowd_probability (I : Instance n m) : IsProbabilityMeasure I.law := by
  have hval : ∀ j, IsProbabilityMeasure (I.valLaw j) := by
    intro j
    constructor
    rw [Instance.valLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      I.f_mass]
  have hκ := I.κ_prob
  have htype : IsProbabilityMeasure I.typeLaw := by
    unfold Instance.typeLaw
    exact Measure.isProbabilityMeasure_map (by fun_prop)
  unfold Instance.law crowdLaw
  refine isProbabilityMeasure_bind .of_discrete (ae_of_all _ fun k => ?_)
  apply Measure.isProbabilityMeasure_map
  exact (measurable_iff_le_map.mpr (iInf_le _ k)).aemeasurable

private lemma utility_integrable {I : Instance n m} {θ : Policy n} {P : Profile n}
    (hP : IsEquilibrium I θ P) {φ : CType n} (hφ : I.IsType φ) :
    Integrable (fun c => utility φ (P.y I θ φ c)) I.law := by
  have hprob := crowd_probability I
  have htime : Measurable (fun c => (P.y I θ φ c).1) :=
    hP.meas_time.comp measurable_prodMk_left
  have hstart (c) : φ.1 ≤ (P.y I θ φ c).1 := by
    have ht := ((hP.feasible φ hφ).time_mem (P.path θ c)).1
    unfold Profile.y Profile.outcome ration
    split <;> exact ht
  unfold utility
  refine Integrable.sub ?_ (hP.int_pay φ hφ)
  refine integrable_finsetSum _ fun j _ => ?_
  have hset : MeasurableSet {c | (P.y I θ φ c).2.1 = some j} :=
    measurable_prodMk_left (hP.meas_alloc j)
  have ha : Measurable (fun c => alloc (P.y I θ φ c).2.1 j) :=
    Measurable.ite hset measurable_const measurable_const
  refine Integrable.of_bound ?_ (φ.2.1 j) (ae_of_all _ fun c => ?_)
  · apply Measurable.aestronglyMeasurable
    fun_prop
  · have hv := hφ.2.1 j
    have he : Real.exp (-φ.2.2 j * ((P.y I θ φ c).1 - φ.1)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (hφ.2.2 j)) (sub_nonneg.mpr (hstart c)))
    unfold alloc
    split
    · rw [mul_one, Real.norm_of_nonneg (mul_nonneg hv (Real.exp_pos _).le)]
      exact mul_le_of_le_one_right hv he
    · simpa using hv

-- Test the proposed purchase at its posted price, before rationing.
private noncomputable def declineLoss (φ : CType n) (r : Rule n) : Rule n := fun p =>
  let d := r p
  if utility φ (d.1, d.2, paid p d) < 0 then (d.1, none) else d

private lemma declineLoss_feasible {I : Instance n m} {φ : CType n} {r : Rule n}
    (hr : FeasibleRule I φ.1 r) : FeasibleRule I φ.1 (declineLoss φ r) := by
  have htime (p) : (declineLoss φ r p).1 = (r p).1 := by
    dsimp only [declineLoss]
    split <;> rfl
  constructor
  · intro p
    rw [htime]
    exact hr.time_mem p
  · intro p j hj
    rw [htime]
    apply hr.finite_price
    dsimp only [declineLoss] at hj
    split at hj
    · contradiction
    · exact hj
  · intro p p' s hp ht
    rw [htime] at ht
    have hpay : paid p' (r p) = paid p (r p) := by
      unfold paid
      rw [hp _ ht]
    simp only [declineLoss, hr.nonanticipating p p' s hp ht, hpay]

private lemma declineLoss_payoff (I : Instance n m) (θ : Policy n) (P : Profile n)
    (φ : CType n) (c : Crowd (CType n)) :
    utility φ (P.outcome I θ φ (declineLoss φ (P.σ φ) (P.path θ c)) c) =
      max (utility φ (P.y I θ φ c)) 0 := by
  let d := P.σ φ (P.path θ c)
  let u := utility φ (d.1, d.2, paid (P.path θ c) d)
  have hcases : utility φ (P.y I θ φ c) = u ∨ utility φ (P.y I θ φ c) = 0 := by
    unfold Profile.y Profile.outcome ration
    split
    · exact Or.inl rfl
    · exact Or.inr (by simp [utility, paid, alloc])
  change utility φ (P.outcome I θ φ (if u < 0 then (d.1, none) else d) c) = _
  split
  · rename_i hu
    have hle : utility φ (P.y I θ φ c) ≤ 0 :=
      hcases.elim (fun h => h.le.trans hu.le) Eq.le
    rw [max_eq_right hle]
    simp [Profile.outcome, ration, Fits, utility, paid, alloc]
  · rename_i hu
    have hge : 0 ≤ utility φ (P.y I θ φ c) :=
      hcases.elim (fun h => (le_of_not_gt hu).trans h.ge) Eq.ge
    rw [max_eq_left hge]
    rfl

theorem solution (I : Instance n m) {θ : Policy n} (_hθ : Admissible I θ) {P : Profile n}
    (hP : IsEquilibrium I θ P) {φ : CType n} (hφ : I.IsType φ) :
    ∀ᵐ c ∂I.law, 0 ≤ utility φ (P.y I θ φ c) := by
  let U := fun c => utility φ (P.y I θ φ c)
  have hi : Integrable U I.law := utility_integrable hP hφ
  have hm : Integrable (fun c => max (U c) 0) I.law := hi.sup (integrable_zero _ _ _)
  have he : (fun c => utility φ (P.outcome I θ φ (declineLoss φ (P.σ φ) (P.path θ c)) c)) =
      (fun c => max (U c) 0) := funext (declineLoss_payoff I θ P φ)
  have hb := hP.best_response φ hφ (declineLoss φ (P.σ φ))
    (declineLoss_feasible (hP.feasible φ hφ)) (by rw [he]; exact hm)
  rw [he] at hb
  have hle : U ≤ᵐ[I.law] (fun c => max (U c) 0) := ae_of_all _ fun _ => le_max_left _ _
  have heq := (integral_eq_iff_of_ae_le hi hm hle).mp
    (le_antisymm (integral_mono_ae hi hm hle) hb)
  filter_upwards [heq] with c hc
  exact (le_max_right (U c) 0).trans hc.ge

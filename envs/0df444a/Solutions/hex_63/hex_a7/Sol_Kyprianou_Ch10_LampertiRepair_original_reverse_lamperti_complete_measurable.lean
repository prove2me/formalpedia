-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.original_reverse_lamperti_complete_measurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T15:29:15.758095+00:00
-- url     : https://prove2.me/submissions/0e325154-6e3b-4704-a8c2-8be6fe311653

import Theorems.hex_38.hex_33.Thm_Kyprianou_Ch10_LampertiRepair_actual_one_start_raw_coupling_from_normalized_splice
import Theorems.hex_4d.hex_be.Thm_Kyprianou_Ch10_LampertiRepair_actual_strong_driver_pair_for_reverse_lamperti
import Theorems.hex_62.hex_2f.Thm_Kyprianou_Ch10_LampertiRepair_measurable_reverse_extension_from_per_start_couplings
import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 850000


theorem solution
    (T : Mechanism.Parameters) :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ Y : CSBPRaw Ω,
        HasBranching Y → HasPathMarkov Y → StageDPathwise.HasAlmostSureCadlag Y →
        HasIdentifiedMechanism Y T →
        ∃ (Ω' : Type) (m' : MeasurableSpace Ω'),
          letI : MeasurableSpace Ω' := m'
          ∃ (lift : Ω' → Ω) (X : Levy.PositiveJumpPaths Ω') (ζ : Ω' → Mass),
            Measurable lift ∧ Measurable ζ ∧ Levy.HasLevyLaw X ∧
            IndependentKilling X ζ ∧ HasKilledLaplaceExponent X ζ T ∧
            (∀ x : Time, 0 < x → Killing.HasExponentialKilling (X.law (x : ℝ)) ζ T.killing) ∧
            (∀ x : Time, 0 < x → (X.law (x : ℝ)).map lift = Y.law x) ∧
            ∀ x : Time, 0 < x → ∀ᵐ w ∂X.law (x : ℝ), ∀ t : Time,
              Killing.atLifetime X.path (Killing.firstLifetime (Levy.firstStrictNegative X.path) ζ) t w =
                lampertiReverse Y (lift w) t := by
  classical
  intro Ω m
  letI : MeasurableSpace Ω := m
  intro Y hB hM hC hID
  have hY : HasCadlagPaths Y := fun x => (hC.1 x).and (hC.2 x)
  obtain ⟨D,mD,hD⟩ := Kyprianou.Ch10.LampertiRepair.actual_strong_driver_pair_for_reverse_lamperti T
  letI : MeasurableSpace D := mD
  obtain ⟨R,E,X,hE,hD,hR,hRaw,hKill,hXP,hXR,hX,hXJ,hI,hExp,hK,hReg,hInc⟩ := hD
  letI : IsProbabilityMeasure E := hE
  letI : Nonempty (D × Mass) := ⟨Classical.choice hD,⊤⟩
  let B := (Ω × (D × Mass)) × D
  let posLaw (x : Time) : Measure B := ((Y.law x).prod (X.law 0)).prod (R.law 0)
  let negLaw (x : ℝ) : Measure B := ((Y.law 0).prod (X.law x)).prod (R.law 0)
  let π (p : B) : Ω := p.1.1
  let χ (p : B) : D × Mass := p.1.2
  have hπ : Measurable π := measurable_fst.comp measurable_fst
  have hχ : Measurable χ := measurable_snd.comp measurable_fst
  let G (x : ℝ) : Measure B :=
    if 0 < x then posLaw x.toNNReal else negLaw x
  have hProb (x : ℝ) : IsProbabilityMeasure (G x) := by
    have H (z : Time) : IsProbabilityMeasure (posLaw z) := by
      letI := Y.probability z
      letI := X.probability 0
      letI := R.probability 0
      exact Measure.prod.instIsProbabilityMeasure _ _
    have H' : IsProbabilityMeasure (negLaw x) := by
      letI := Y.probability 0
      letI := X.probability x
      letI := R.probability 0
      exact Measure.prod.instIsProbabilityMeasure _ _
    by_cases h : 0 < x
    · simpa only [G,if_pos h] using H x.toNNReal
    · simpa only [G,if_neg h] using H'
  have H (x : Time) (hx : 0 < x) := Kyprianou.Ch10.LampertiRepair.actual_one_start_raw_coupling_from_normalized_splice Y hB hM hY T hID
    X hX hXJ Prod.snd measurable_snd hExp hI hK R hR E hKill hRaw x hx (hReg (x : ℝ))
      (fun a => (hInc (x : ℝ) a).1) (fun a => (hInc (x : ℝ) a).2)
  choose V K hV hKm hLaw hPath hCopy using H
  let F (x : ℝ) (t : Time) (p : B) : ℝ :=
    if h : 0 < x then V x.toNNReal (Real.toNNReal_pos.mpr h) t p else X.path t (χ p)
  let C (x : ℝ) (p : B) : Mass :=
    if h : 0 < x then K x.toNNReal (Real.toNNReal_pos.mpr h) p else (χ p).2
  have hFm (x : ℝ) (t : Time) : Measurable (F x t) := by
    by_cases hx : 0 < x
    · simpa only [F,dif_pos hx] using hV x.toNNReal (Real.toNNReal_pos.mpr hx) t
    · simpa only [F,dif_neg hx,Function.comp_def] using (X.coordinate_measurable t).comp hχ
  have hCm (x : ℝ) : Measurable (C x) := by
    by_cases hx : 0 < x
    · simpa only [C,dif_pos hx] using hKm x.toNNReal (Real.toNNReal_pos.mpr hx)
    · simpa only [C,dif_neg hx,Function.comp_def] using (measurable_snd.comp hχ : Measurable (Prod.snd ∘ χ))
  have hJoint (x : ℝ) : (X.law x).map (fun p => (p.2,fun t => X.path t p)) =
      E.prod ((R.law x).map (fun w t => R.path t w)) := by
    letI := R.probability x
    let obs (w : D) (t : Time) := R.path t w
    have ho : Measurable obs := measurable_pi_lambda _ R.coordinate_measurable
    letI : IsProbabilityMeasure ((R.law x).map obs) := Measure.isProbabilityMeasure_map ho.aemeasurable
    rw [hXP]
    simp_rw [hXR]
    change ((R.law x).prod E).map (Prod.swap ∘ Prod.map obs id) = _
    rw [← Measure.map_map measurable_swap (ho.prodMap measurable_id),
      ← Measure.map_prod_map _ _ ho measurable_id,Measure.map_id,Measure.prod_swap]
  have hχLaw (x : ℝ) : (negLaw x).map χ = X.law x := by
    letI := Y.probability 0
    letI := X.probability x
    letI := R.probability 0
    change (((Y.law 0).prod (X.law x)).prod (R.law 0)).map (Prod.snd ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_snd measurable_fst,
      Measure.map_fst_prod,measure_univ,one_smul,Measure.map_snd_prod,measure_univ,one_smul]
  have hSame (x : ℝ) : (G x).map (fun w => (C x w,fun t => F x t w)) =
      (X.law x).map (fun w => (w.2,fun t => X.path t w)) := by
    rw [hJoint]
    by_cases hx : 0 < x
    · simp only [G,if_pos hx,F,C,dif_pos hx]
      have h := hLaw x.toNNReal (Real.toNNReal_pos.mpr hx)
      simpa only [Real.coe_toNNReal _ hx.le] using h
    · simp only [G,if_neg hx,F,C,dif_neg hx]
      let obs (w : D × Mass) := (w.2,fun t => X.path t w)
      have hObs : Measurable obs := measurable_snd.prodMk (measurable_pi_lambda _ X.coordinate_measurable)
      change (negLaw x).map (obs ∘ χ) = _
      rw [← Measure.map_map hObs hχ,hχLaw,← hJoint]
  have hPaths (x : ℝ) :
      ∀ᵐ w ∂G x, (∀ t, ContinuousWithinAt (fun s => F x s w) (Ici t) t) ∧
        ∀ t : Time, 0 < t → ∃ l : ℝ, Tendsto (fun s => F x s w) (𝓝[<] t) (𝓝 l) ∧ l ≤ F x t w := by
    by_cases hx : 0 < x
    · simpa only [G,if_pos hx,F,dif_pos hx] using hPath x.toNNReal (Real.toNNReal_pos.mpr hx)
    · rw [show G x = negLaw x from if_neg hx]
      refine Eventually.of_forall fun w => ⟨?_,?_⟩
      · intro t
        change Tendsto (fun s => F x s w) (𝓝[≥] t) (𝓝 (F x t w))
        simpa only [F,dif_neg hx] using hX.1 (χ w) t
      · intro t ht
        exact ⟨X.leftLimit t (χ w),by simpa only [F,dif_neg hx] using X.left_limit_correct (χ w) t ht,
          by simpa only [F,dif_neg hx] using X.no_negative_jump (χ w) t ht⟩
  have hLiftY (x : Time) (hx : 0 < x) : (G (x : ℝ)).map π = Y.law x := by
    letI := Y.probability x
    letI := X.probability 0
    letI := R.probability 0
    have he : G (x : ℝ) = posLaw x := by
      simp only [G,if_pos (NNReal.coe_pos.mpr hx),Real.toNNReal_coe]
    rw [he]
    change (((Y.law x).prod (X.law 0)).prod (R.law 0)).map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst,
      Measure.map_fst_prod,measure_univ,one_smul,Measure.map_fst_prod,measure_univ,one_smul]
  have hMatch (x : Time) (hx : 0 < x) : ∀ᵐ p ∂G (x : ℝ), ∀ t : Time,
      Killing.atLifetime (F (x : ℝ))
        (Killing.firstLifetime (Levy.firstStrictNegative (F (x : ℝ))) (C (x : ℝ))) t p =
        lampertiReverse Y (π p) t := by
    simpa only [G,if_pos (NNReal.coe_pos.mpr hx),F,C,dif_pos (NNReal.coe_pos.mpr hx),Real.toNNReal_coe,π] using hCopy x hx
  have hKC (x : Time) (_ : 0 < x) : Killing.HasExponentialKilling (X.law (x : ℝ)) Prod.snd T.killing := by
    intro t
    letI := R.probability (x : ℝ)
    rw [hXP,show {w : D × Mass | (t : Mass) < w.2} = univ ×ˢ {z | (t : Mass) < z} by ext p; simp,
      Measure.prod_prod,measure_univ,one_mul]
    exact hKill t
  exact Kyprianou.Ch10.LampertiRepair.measurable_reverse_extension_from_per_start_couplings Y T X Prod.snd measurable_snd hX hI hExp hKC
    G hProb F C (fun _ => π) hFm hCm (fun _ => hπ) hSame hPaths hLiftY hMatch

-- Prove2me | solution 1 for ExPostPrivacy.whitehouse_lemma_B_5
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:39:03.662546+00:00
-- url     : https://prove2.me/submissions/1c988e2c-92bb-4785-891d-4c6ec21e6559
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_d4.hex_da.Thm_ExPostPrivacy_brownian_start_density
import Theorems.hex_8a.hex_8c.Thm_ExPostPrivacy_adaptive_bridge_step
import Theorems.hex_a1.hex_0d.Thm_ExPostPrivacy_weighted_walk_step
import Definitions.hex_c0.hex_06.Def_ExPostPrivacy_Adaptive

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

open ExPostPrivacy

private theorem sample_meas {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    {B : ℝ≥0 → Ω → Vec d} {μ : Measure Ω} (hB : VectorBM B μ) (T : Clock d)
    (a : Vec d) : Measurable (sample T B a) := by
  have aux : ∀ n, Measurable (fun w => collected T (fun t => a + B t w) n) := by
    intro n
    induction n with
    | zero => simp [collected, measurable_const]
    | succ n ih =>
      let C := fun w => collected T (fun t => a + B t w) n
      have hZ : Measurable (fun w => a + B (T.time n (C w)) w) :=
        measurable_const.add (hB.2.1.comp (((T.meas n).comp ih).prodMk measurable_id))
      apply measurable_pi_lambda
      intro i
      by_cases h : i = n
      · subst i
        simpa only [collected, Function.update_self] using hZ
      · simp only [collected, Function.update_of_ne h]
        exact (measurable_pi_apply i).comp ih
  exact measurable_pi_lambda _ (fun n => (measurable_pi_apply n).comp (aux (n+1)))

theorem solution {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    (B : ℝ≥0 → Ω → Vec d) (μ : Measure Ω) (hB : VectorBM B μ) (T : Clock d)
    (a : Vec d) (n : ℕ) :
    (sequenceLaw T B μ a).map (clip n) =
      (referenceLaw T n).withDensity (fun y => ENNReal.ofReal
        (normalAt a (T.time n y) (y n) / normalAt 0 (T.time 0 y) (y 0))) := by
  induction n with
  | zero =>
    let s := T.time 0 0
    let γ := Measure.pi (fun _ : Fin d => gaussianReal 0 1)
    let C := fun (x : Vec d) (_ : ℕ) => x
    let f := fun z : Vec d => Real.sqrt (s : ℝ) • z
    have hm : Measurable C := measurable_pi_lambda _ (fun _ => measurable_id)
    have hf : Measurable f := by unfold f; fun_prop
    have hc : Measurable (clip (Y := Vec d) 0) :=
      measurable_pi_lambda _ (fun i => measurable_pi_apply (min i 0))
    have hs : Measurable (fun w => a + B s w) :=
      measurable_const.add (hB.2.1.comp (measurable_const.prodMk measurable_id))
    have h0 (y : Trace d) : T.time 0 y = s := T.past 0 y 0 (by intro i hi; omega)
    have hobs : (sequenceLaw T B μ a).map (clip 0) =
        (μ.map (fun w => a + B s w)).map C := by
      unfold sequenceLaw
      rw [Measure.map_map hc (sample_meas hB T a), Measure.map_map hm hs]
      apply congrArg (fun g => μ.map g)
      funext w i
      simp only [Function.comp_apply, clip, Nat.min_zero, sample, collected, Function.update_self]
      rfl
    have href : referenceLaw T 0 = (γ.map f).map C := by
      let M := Measure.pi (fun _ : Fin (0+1) => γ)
      let e := fun u : Fin (0+1) → Vec d => u (Fin.ofNat (0+1) 0)
      have he : M.map e = γ :=
        (measurePreserving_eval (fun _ : Fin (0+1) => γ) (Fin.ofNat (0+1) 0)).map_eq
      have hme : Measurable e := measurable_pi_apply _
      calc
        _ = ((M.map e).map f).map C := by
          rw [Measure.map_map hf hme, Measure.map_map hm (hf.comp hme)]
          rfl
        _ = _ := by rw [he]
    let G := fun y : Trace d => ENNReal.ofReal
      (normalAt a (T.time 0 y) (y 0) / normalAt 0 (T.time 0 y) (y 0))
    have hg : Measurable G := by
      have ht := T.meas 0
      unfold G normalAt square
      fun_prop
    have hden := brownian_start_density B μ hB s (T.pos 0 0) a
    dsimp only at hden
    rw [hobs, href, hden]
    ext S hS
    rw [Measure.map_apply hm hS, withDensity_apply _ (hm hS), withDensity_apply _ hS,
      setLIntegral_map hS hg hm]
    simp only [G, h0, C, f, γ]
  | succ n ih =>
    have hstep := adaptive_bridge_step B μ hB T a n
    dsimp only at hstep
    rw [hstep, ih]
    exact weighted_walk_step T a n

-- Prove2me | solution 1 for ExPostPrivacy.eq_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:31:03.092155+00:00
-- url     : https://prove2.me/submissions/bb90e699-fa08-4d25-a735-0f50cffd7b63
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_ed.hex_50.Thm_ExPostPrivacy_conditional_mgf_product
import Theorems.hex_d9.hex_0a.Thm_ExPostPrivacy_tilt
import Definitions.hex_28.hex_07.Def_ExPostPrivacy_Martingales

open MeasureTheory ProbabilityTheory PrivInfoHier.Main
open scoped ENNReal NNReal

open ExPostPrivacy
private theorem mo {d : ℕ} (s : Stop d) : Measurable s.observe := by
  have h : Measurable (fun p : ℕ × Trace d => clip p.1 p.2) :=
    measurable_from_prod_countable_right (fun n =>
      measurable_pi_lambda _ (fun i => measurable_pi_apply (min i n)))
  exact s.meas.prodMk (h.comp (s.meas.prodMk measurable_id))

private theorem scalar_tilt (g : Schedule) (s : Stop 1) (μ : Measure (Trace 1))
    (hm : BrownianPath g μ) (r : ℝ) :
    (∫⁻ y, ENNReal.ofReal (Real.exp (r*y.1 - r^2*y.2)) ∂μ.map (stoppedScalar g s)) = 1 := by
  have hμ := hm.1
  have hp (a : Vec 1) : IsProbabilityMeasure (s.law μ a) := by
    have h : IsProbabilityMeasure (shifted μ a) :=
      Measure.isProbabilityMeasure_map
        (show Measurable (fun w : Trace 1 => fun i => a + w i)
         from measurable_pi_lambda _ (fun i => measurable_const.add (measurable_pi_apply i))).aemeasurable
    exact Measure.isProbabilityMeasure_map (mo s).aemeasurable
  let F := fun y : Report 1 => (y.2 y.1 0 / g.t y.1, 1 / (2*g.t y.1))
  have hf : Measurable F := by
    apply measurable_from_prod_countable_right
    intro n
    change Measurable (fun y : Trace 1 => (y n 0 / g.t n, 1 / (2*g.t n)))
    fun_prop
  have he : μ.map (stoppedScalar g s) = (s.law μ 0).map F := by
    have hz : shifted μ 0 = μ := by simp [shifted]
    rw [Stop.law,hz,Measure.map_map hf (mo s)]
    congr 1
    funext w
    simp [F, Function.comp, stoppedScalar, Stop.observe, clip]
  have ht := congrArg (fun p : Measure (Report 1) => p Set.univ)
    (tilt g μ hm s 0 (-1) r)
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, measure_univ] at ht
  rw [he, lintegral_map (by fun_prop) hf]
  refine Eq.trans (lintegral_congr ?_) ht
  intro y
  simp [F, driftLoss, square, Fin.sum_univ_one]
  congr 2
  ring


theorem solution {X R Y : Type} [MeasurableSpace R] [StandardBorelSpace R]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    (P : Process X R Y) (A : RequestStrategy R Y) (x : X)
    (z : (n : ℕ) → Hist R Y n × R → Y → ℝ) (c : Charge R Y)
    (hz : ∀ n, Measurable (Function.uncurry (z n)))
    (hs : ∀ n h, ∃ (g : Schedule) (s : Stop 1) (μ : Measure (Trace 1)), BrownianPath g μ ∧
      ((P.rule n h).law x).map (fun y => (z n h y, c.val n h y)) = μ.map (stoppedScalar g s))
    (r : ℝ) :
    let ν := interLaw P A x
    let M := expProduct z c r
    (∀ w, M 0 w = 1) ∧ ∀ n, Integrable (M n) ν ∧
      ∀ S : Set (Hist R Y n), MeasurableSet S →
        let E := {w : Path R Y | (fun i : Fin n => w i.val) ∈ S}
        (∫ w in E, M (n+1) w ∂ν) ≤ ∫ w in E, M n w ∂ν := by
  refine ⟨fun w => by simp [expProduct], ?_⟩
  let l := fun n h y => r * z n h y - r^2 * c.val n h y
  have hl : ∀ n, Measurable (Function.uncurry (l n)) :=
    fun n => (measurable_const.mul (hz n)).sub (measurable_const.mul (c.meas n))
  refine conditional_mgf_product P A x l hl ?_
  intro n h
  obtain ⟨g,s,μ,hm,he⟩ := hs n h
  have hm' : Measurable (fun y => (z n h y, c.val n h y)) :=
    ((hz n).prodMk (c.meas n)).comp (measurable_const.prodMk measurable_id)
  have ht := scalar_tilt g s μ hm r
  rw [← he, lintegral_map (by fun_prop) hm'] at ht
  exact ht.le

-- Prove2me | solution 1 for Noba2018.Periodic.optimality
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T17:46:53.696385+00:00
-- url     : https://prove2.me/submissions/16ffb4b8-039f-4a94-a8cc-fe9d12a48210
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_98.hex_37.Thm_Noba2018_Periodic_proposition4_1
import Theorems.hex_bd.hex_1d.Thm_Noba2018_Periodic_barrier_construction
import Theorems.hex_a6.hex_8a.Thm_Noba2018_Periodic_lemma3_1
import Theorems.hex_12.hex_45.Thm_Noba2018_Periodic_profile_regular_domain
import Theorems.hex_a6.hex_b0.Thm_Noba2018_Periodic_lemma5_3
import Theorems.hex_3a.hex_79.Thm_Noba2018_Periodic_lemma5_5
import Theorems.hex_24.hex_89.Thm_Noba2018_Periodic_lemma5_1
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L)
    (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T) :
    let b := candidate L q r W
    0 ≤ b ∧ ∀ x ≥ 0,
      IsPolicy L x T (barrierPayments L x b T) ∧
      actualBarrier L q x b T = optimalValue L q x T ∧
      optimalValue L q x T = ENNReal.ofReal (profile L q r W V b x) := by
  dsimp only
  let b := candidate L q r W
  let f := profile L q r W V b
  let a := fun x => barrierPayments L x b T
  have hb : 0 ≤ b := (proposition4_1 L hL q r hq hr W V hW hV hcm).1
  have hAtt (x : ℝ) (hx : 0 ≤ x) :
      IsPolicy L x T (a x) ∧ policyValue L q x T (a x) = ENNReal.ofReal (f x) :=
    ⟨(barrier_construction L hL r T hT x b hx hb).1,
      (lemma3_1 L hL q r hq hr W V hW hV T hT b hb x hx).1⟩
  have hf := profile_regular_domain L hL q r hq hr W V hW hV hcm
  have hgen : ∀ x > 0, L.GeneratorIntegrable f x ∧
      discountedGenerator L q f x + r * intervention f x ≤ 0 := by
    intro x hx
    refine ⟨hf.2.2.2.2 x hx, ?_⟩
    rw [lemma5_3 L hL q r hq hr W V hW hV hcm x hx,
        lemma5_5 L hL q r hq hr W V hW hV hcm x hx.le]
    change (if x ≤ b then 0 else -r * (x-b+f b-f x)) +
      r * (if x ≤ b then 0 else x-b+f b-f x) ≤ 0
    by_cases hxb : x ≤ b <;> simp only [hxb, if_true, if_false] <;> ring_nf <;> exact le_rfl
  have hopt := lemma5_1 L hL q r hq T hT f a hf.2.2.1 hf.2.2.2.1
    (hf.1 b hb).1 hf.2.1 hAtt hgen
  refine ⟨hb, fun x hx => ⟨(hAtt x hx).1, hopt x hx, ?_⟩⟩
  exact (hopt x hx).symm.trans (hAtt x hx).2

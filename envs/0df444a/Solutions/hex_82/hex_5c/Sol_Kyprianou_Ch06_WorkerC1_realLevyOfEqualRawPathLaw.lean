-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.realLevyOfEqualRawPathLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T05:11:28.579959+00:00
-- url     : https://prove2.me/submissions/0ef69bef-48c2-4155-86a3-45fec92d816c

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06
theorem solution
    {Omega Xi : Type} [MeasurableSpace Omega] [MeasurableSpace Xi]
    (P : Measure Omega) (Q : Measure Xi)
    (X : NNReal → Omega → Real) (Y : NNReal → Xi → Real)
    (hX : IsRealLevyProcess P X)
    (hYm : ∀ t, Measurable (Y t))
    (hYpath : ∀ᵐ w ∂Q, ∀ t : NNReal,
      ContinuousWithinAt (fun u => Y u w) (Ici t) t ∧
      (t = 0 ∨ ∃ x : Real, Tendsto (fun u => Y u w) (nhdsWithin t (Iio t)) (nhds x)))
    (hLaw : Measure.map (fun w t => Y t w) Q = Measure.map (fun w t => X t w) P) :
    IsRealLevyProcess Q Y := by
  let x : Omega → NNReal → Real := fun w t => X t w
  let y : Xi → NNReal → Real := fun w t => Y t w
  have hx : Measurable x := measurable_pi_lambda _ hX.1
  have hy : Measurable y := measurable_pi_lambda _ hYm
  have hMap (g : (NNReal → Real) → Real) (hg : Measurable g) :
      Measure.map (g ∘ y) Q = Measure.map (g ∘ x) P := by
    rw [← Measure.map_map hg hy,← Measure.map_map hg hx]
    exact congrArg (Measure.map g) hLaw
  have hSet (B : Set (NNReal → Real)) (hB : MeasurableSet B) :
      Q (y ⁻¹' B) = P (x ⁻¹' B) := by
    rw [← Measure.map_apply hy hB,← Measure.map_apply hx hB]
    exact congrArg (fun m : Measure (NNReal → Real) => m B) hLaw
  refine ⟨hYm,?_,?_,?_,hYpath⟩
  · have hb : MeasurableSet {f : NNReal → Real | f 0 ≠ 0} :=
      (measurableSet_eq_fun (measurable_pi_apply (0 : NNReal)) measurable_const).compl
    have he : Q {w | Y 0 w ≠ 0} = P {w | X 0 w ≠ 0} :=
      hSet {f | f 0 ≠ 0} hb
    exact ae_iff.mpr (he.trans (ae_iff.mp hX.2.1))
  · intro s t
    let g : (NNReal → Real) → Real := fun f => f (s+t) - f s
    have hg : Measurable g := (measurable_pi_apply (s+t)).sub (measurable_pi_apply s)
    calc
      _ = Measure.map (fun w => X (s+t) w - X s w) P := hMap g hg
      _ = Measure.map (X t) P := hX.2.2.1 s t
      _ = _ := (hMap (fun f => f t) (measurable_pi_apply t)).symm
  · intro n times htimes A hA
    let B : Set (NNReal → Real) := {f | ∀ i : Fin n, f (times i.succ) - f (times i.castSucc) ∈ A i}
    have hm (i : Fin n) : Measurable (fun f : NNReal → Real =>
        f (times i.succ) - f (times i.castSucc)) :=
      (measurable_pi_apply _).sub (measurable_pi_apply _)
    have hB : MeasurableSet B := by
      have he : B = ⋂ i : Fin n, {f : NNReal → Real | f (times i.succ) - f (times i.castSucc) ∈ A i} := by
        ext f; simp [B]
      rw [he]
      exact MeasurableSet.iInter fun i => hm i (hA i)
    rw [show Q {w | ∀ i : Fin n, Y (times i.succ) w - Y (times i.castSucc) w ∈ A i} =
      P {w | ∀ i : Fin n, X (times i.succ) w - X (times i.castSucc) w ∈ A i} from hSet B hB]
    rw [hX.2.2.2.1 n times htimes A hA]
    apply Finset.prod_congr rfl
    intro i _
    exact (hSet {f | f (times i.succ) - f (times i.castSucc) ∈ A i} (hm i (hA i))).symm

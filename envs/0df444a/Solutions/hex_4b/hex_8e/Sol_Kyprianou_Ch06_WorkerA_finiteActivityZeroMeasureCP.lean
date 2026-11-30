-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.finiteActivityZeroMeasureCP
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:55:08.720133+00:00
-- url     : https://prove2.me/submissions/c89e68e6-be4a-40a3-8958-7c0a59b0dd79

import Theorems.hex_b7.hex_61.Thm_AvramDividend_Classical_avram_p4_f15_continuousWithin_positive_rational_witness
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.HasLaw
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open ProbabilityTheory Kyprianou.Ch06 Set Topology
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (b : Real) (sigma2 : NNReal) (nu : Measure Real)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 nu)
    (hBV : (sigma2 = 0 ∧
      (∫⁻ x in Set.Ioo (-1 : Real) 1, ENNReal.ofReal |x| ∂nu) < ⊤))
    (hDrift : (b - ∫ x in Set.Ioo (-1 : Real) 1, x ∂nu) = 0)
    (hFinite : nu Set.univ < ⊤)
    (hZero : nu = 0) :
    Kyprianou.Ch06.IsCompoundPoissonProcess P X := by
  have hb : b = 0 := by simpa [hZero] using hDrift
  have hm (t : NNReal) : ∀ᵐ w ∂P, X t w = 0 := by
    have hmeas : AEMeasurable (X t) P := (hX.1 t).aemeasurable
    letI : IsProbabilityMeasure (P.map (X t)) := Measure.isProbabilityMeasure_map hmeas
    have hmap : P.map (X t) = Measure.dirac (0 : Real) := by
      apply Measure.ext_of_charFun
      funext xi
      rw [charFun_apply_real,integral_map hmeas (by fun_prop)]
      have heq : (fun w => Complex.exp ((xi : Complex) * (X t w : Complex) * Complex.I)) =
          fun w => Complex.exp (Complex.I * (↑(xi * X t w) : Complex)) := by
        funext w
        push_cast
        congr 1
        ring
      rw [heq,hTriplet.2.2.2 t xi,charFun_dirac]
      simp [hZero,hBV.1,hb,Real.inner_apply]
    exact (show HasLaw (X t) (Measure.dirac (0 : Real)) P from ⟨hmeas,hmap⟩).ae_eq_of_dirac
  have hq : ∀ᵐ w ∂P, ∀ q : ℚ≥0, X (q : NNReal) w = 0 :=
    ae_all_iff.mpr (fun q => hm (q : NNReal))
  left
  filter_upwards [hq,hX.2.2.2.2] with w hw hc
  intro t
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · obtain ⟨q,_,_,hq⟩ :=
      AvramDividend.Classical.avram_p4_f15_continuousWithin_positive_rational_witness
        (fun u => -X u w) t (t+1) (by simp) (neg_pos.mpr h) (hc t).1.neg
    simpa [hw q] using hq
  · obtain ⟨q,_,_,hq⟩ :=
      AvramDividend.Classical.avram_p4_f15_continuousWithin_positive_rational_witness
        (fun u => X u w) t (t+1) (by simp) h (hc t).1
    simpa [hw q] using hq

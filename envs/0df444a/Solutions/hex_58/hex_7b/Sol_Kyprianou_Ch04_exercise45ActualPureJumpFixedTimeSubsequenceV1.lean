-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45ActualPureJumpFixedTimeSubsequenceV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:52:56.13627+00:00
-- url     : https://prove2.me/submissions/57d0ee2c-9624-4020-a367-b188fe289d9e

import Theorems.hex_c9.hex_c8.Thm_Kyprianou_Ch04_exercise45CanonicalPureJumpCutoffWitnessV1
import Theorems.hex_5e.hex_58.Thm_Kyprianou_Ch04_exercise45PhysicalWindowIntegrableV1
import Theorems.hex_f4.hex_44.Thm_Kyprianou_Ch04_exercise45PhysicalCutoffPathFunctionalV1
import Theorems.hex_10.hex_cd.Thm_Kyprianou_Ch04_exercise45PathLawCutoffTransferV1
import Mathlib
import Definitions.hex_32.hex_aa.Def_Kyprianou_Ch04_Exercise4_5CertificationV3
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson
open scoped NNReal ENNReal Classical
set_option autoImplicit false

open Kyprianou.Ch04
theorem solution :
  ∀ {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P] (X :
  NNReal -> Omega -> Real) (hLevy : ProbabilityTheory.IsLevyProcess X P) (triplet :
  ProbabilityTheory.LevyKhintchineTriple) [SigmaFinite triplet.levyMeasure] (hNoGaussian :
  triplet.gaussianVariance = 0) (hTriplet : ∀ (t : NNReal) (xi : Real), charFun (P.map (X t)) xi =
  Complex.exp (((t : Real) : Complex) * Kyprianou.Ch01.levyTripleExponent triplet xi)) (N :
  PoissonRandomMeasure.{0,0,0} P triplet.levyMeasure) (Xleft : NNReal -> Omega -> Real) (hLeft :
  ∀ᵐ omega : Omega ∂P, ∀ t : NNReal, 0 < t -> Tendsto (fun s : NNReal => X s omega) (nhdsWithin t
  (Set.Iio t)) (nhds (Xleft t omega))) (hLeftZero : ∀ᵐ w ∂P, Xleft 0 w = X 0 w) (hNLaw : ∀ᵐ omega
  : Omega ∂P, N.N omega = Kyprianou.Ch04.pathJumpMeasure X Xleft omega),
    let X2 : NNReal → Omega → ℝ := fun t w =>
      triplet.drift * (t : ℝ) +
        ∫ z in Icc (0 : ℝ) (t : ℝ) ×ˢ {x : ℝ | 1 ≤ |x|}, z.2 ∂(N.N w)
    let Y : ℝ → NNReal → Omega → ℝ := fun e t w =>
      X2 t w + (∫ z in Icc (0 : ℝ) (t : ℝ) ×ˢ {x : ℝ | e < |x| ∧ |x| < 1},
        z.2 ∂(N.N w)) -
        (t : ℝ) * ∫ x in {x : ℝ | e < |x| ∧ |x| < 1}, x ∂triplet.levyMeasure
    ∀ t : NNReal, ∃ e : ℕ → ℝ,
      Tendsto e atTop (nhdsWithin (0 : ℝ) (Ioi 0)) ∧
      (∀ᵐ w ∂P, Tendsto (fun n => Y (e n) t w) atTop (nhds (X t w))) := by
  intro Ω m P hP X hX triplet hSigma hGaussian hTriplet N L hL hL0 hN V Y T
  obtain ⟨Λ,mΛ,Q,Z,LZ,e,hQ,hZ,hChar,hPos,he,hLZ,hLim⟩ :=
    exercise45CanonicalPureJumpCutoffWitnessV1 triplet hGaussian T
  letI : MeasurableSpace Λ := mΛ
  letI : IsProbabilityMeasure Q := hQ
  choose G hG hRep using fun n => exercise45PhysicalCutoffPathFunctionalV1
    triplet.levyMeasure triplet.drift T (e n) (hPos n)
  have hcanonical : ∀ᵐ w ∂Q, Tendsto (fun n => G n (fun t => Z t w)) atTop (nhds (Z T w)) := by
    filter_upwards [hZ.cadlag_ae,hLZ,hLim] with w hz hl hlim
    exact hlim.2.2.congr fun n => (hRep n (fun t => Z t w) (fun t => LZ t w)
      (fun t => (hz t).1) hl hlim.1 (hlim.2.1 n)).symm
  have htransfer := exercise45PathLawCutoffTransferV1 P Q X Z hX hZ
    (fun t ξ => (hTriplet t ξ).trans (hChar t ξ).symm) T G hG hcanonical
  have hLarge := exercise45PhysicalWindowIntegrableV1 P triplet.levyMeasure
    triplet.levyMeasure_isLevyMeasure N X L hX hL hN (1/2) (by norm_num)
  have hSmall := ae_all_iff.mpr fun n => exercise45PhysicalWindowIntegrableV1 P
    triplet.levyMeasure triplet.levyMeasure_isLevyMeasure N X L hX hL hN (e n) (hPos n)
  refine ⟨e,he,?_⟩
  filter_upwards [htransfer,hX.cadlag_ae,hL,hN,hLarge,hSmall] with w ht hx hl hn hb hs
  apply ht.congr
  intro n
  have h1 := hb T {x : ℝ | 1 ≤ |x|} (fun x hx => by
    change 1 ≤ |x| at hx
    exact lt_of_lt_of_le (by norm_num) hx)
  have h2 := hs n T {x : ℝ | e n < |x| ∧ |x| < 1} (fun x hx => hx.1)
  have h := hRep n (fun t => X t w) (fun t => L t w) (fun t => (hx t).1) hl h1 h2
  change G n (fun t => X t w) = Y (e n) T w
  dsimp only [Y,V]
  rw [hn]
  exact h

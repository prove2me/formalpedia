-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45FiniteCutoffPathIdentityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-26T12:31:12.301473+00:00
-- url     : https://prove2.me/submissions/02960eaf-37af-4f0f-aa2f-cf8753dd423c

import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_d3.hex_0d.Def_Kyprianou_Ch04_PathJumpAndItoIntegral
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_2f.hex_cb.Def_Kyprianou_Ch04_StochasticIntegralUCPV2
import Theorems.hex_68.hex_58.Thm_Kyprianou_Ch04_exercise45PhysicalLargeJumpGridV1
import Theorems.hex_0d.hex_54.Thm_Kyprianou_Ch04_exercise45PhysicalFiniteCutoffItoV1
open MeasureTheory Set
open MeasureTheory ProbabilityTheory Filter ProbabilityTheory LevyStochCalc.Poisson
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Assemble the explicit physical drift and large-mark integral. -/
theorem solution : ∀ {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] (F : Filtration NNReal (inferInstance : MeasurableSpace Omega)) (X :
    NNReal -> Omega -> Real) (hLevy : ProbabilityTheory.IsLevyProcess X P) (triplet :
    ProbabilityTheory.LevyKhintchineTriple) [SigmaFinite triplet.levyMeasure] (hNoGaussian :
    triplet.gaussianVariance = 0) (hTriplet : ∀ (t : NNReal) (xi : Real), charFun (P.map (X t)) xi
    = Complex.exp (((t : Real) : Complex) * Kyprianou.Ch01.levyTripleExponent triplet xi))
    (hFiltration : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F) (N :
    PoissonRandomMeasure.{0,0,0} P triplet.levyMeasure) (Xleft : NNReal -> Omega -> Real) (hLeft :
    ∀ᵐ omega : Omega ∂P, ∀ t : NNReal, 0 < t -> Tendsto (fun s : NNReal => X s omega) (nhdsWithin
    t (Set.Iio t)) (nhds (Xleft t omega))) (hNLaw : ∀ᵐ omega : Omega ∂P, N.N omega =
    Kyprianou.Ch04.pathJumpMeasure X Xleft omega) (f fTime fSpace fSpace2 : Real -> Real -> Real)
    (hTime : ∀ s x : Real, fTime s x = deriv (fun u : Real => f u x) s) (hSpace : ∀ s x : Real,
    fSpace s x = deriv (fun u : Real => f s u) x) (hSpace2 : ∀ s x : Real, fSpace2 s x = deriv
    (fun u : Real => fSpace s u) x) (hSmoothTime : ∀ x : Real, ContDiff Real 1 (fun s => f s x))
    (hSmoothSpace : ∀ s : Real, ContDiff Real 2 (fun x => f s x)) (hJoint : ContinuousOn (fun z :
    Real × Real => f z.1 z.2) (Set.Ici (0 : Real) ×ˢ Set.univ) ∧ ContinuousOn (fun z : Real × Real
    => fTime z.1 z.2) (Set.Ici (0 : Real) ×ˢ Set.univ) ∧ ContinuousOn (fun z : Real × Real =>
    fSpace z.1 z.2) (Set.Ici (0 : Real) ×ˢ Set.univ) ∧ ContinuousOn (fun z : Real × Real =>
    fSpace2 z.1 z.2) (Set.Ici (0 : Real) ×ˢ Set.univ)) (K : Real) (hK : 0 < K) (hBound : ∀ s x :
    Real, 0 ≤ s -> |f s x| ≤ K ∧ |fTime s x| ≤ K ∧ |fSpace s x| ≤ K ∧ |fSpace2 s x| ≤ K) (Xeps :
    Real -> NNReal -> Omega -> Real) (XepsLeft : Real -> NNReal -> Omega -> Real) (X2 : NNReal ->
    Omega -> Real) (hXepsInitial : ∀ epsilon omega, 0 < epsilon -> epsilon < 1 -> Xeps epsilon 0
    omega = X 0 omega) (hXepsLeft : ∀ epsilon : Real, 0 < epsilon -> epsilon < 1 -> ∀ᵐ omega :
    Omega ∂P, ∀ t : NNReal, 0 < t -> Tendsto (fun s : NNReal => Xeps epsilon s omega) (nhdsWithin
    t (Set.Iio t)) (nhds (XepsLeft epsilon t omega))) (hX2Representation : ∀ t omega, X2 t omega =
    triplet.drift * (t : Real) + ∫ z in Set.prod (Set.Icc (0 : Real) (t : Real)) {x : Real | 1 ≤
    |x|}, z.2 ∂(N.N omega)) (hXepsRepresentation : ∀ (epsilon : Real), 0 < epsilon -> epsilon < 1
    -> ∀ t omega, Xeps epsilon t omega = X2 t omega + (∫ z in Set.prod (Set.Icc (0 : Real) (t :
    Real)) {x : Real | epsilon < |x| ∧ |x| < 1}, z.2 ∂(N.N omega)) - (t : Real) * (∫ x in {x :
    Real | epsilon < |x| ∧ |x| < 1}, x ∂triplet.levyMeasure)), ∀ epsilon : Real, 0 < epsilon ->
    epsilon < 1 -> let M : NNReal → Omega → Real := fun t omega => (∫ z in Set.prod (Set.Icc (0 :
    Real) (t : Real)) {x : Real | epsilon < |x| ∧ |x| < 1}, z.2 * fSpace z.1 (XepsLeft epsilon
    (Real.toNNReal z.1) omega) ∂(N.N omega)) - (∫ s in Set.Icc (0 : Real) (t : Real), (∫ x in {x :
    Real | epsilon < |x| ∧ |x| < 1}, x * fSpace s (XepsLeft epsilon (Real.toNNReal s) omega)
    ∂triplet.levyMeasure) ∂volume); ∃ x2Integral : NNReal → Omega → Real, (∀ᵐ omega : Omega ∂P, ∀ t
    : NNReal, Tendsto (fun n : Nat => ∑ k ∈ Finset.range n, let u : NNReal := t * (k : NNReal) /
    (n : NNReal); let v : NNReal := t * ((k + 1 : Nat) : NNReal) / (n : NNReal); fSpace (u : Real)
    (XepsLeft epsilon u omega) * (X2 v omega - X2 u omega)) atTop (nhds (x2Integral t omega))) ∧
    (∀ᵐ omega : Omega ∂P, ∀ t : NNReal, f (t : Real) (Xeps epsilon t omega) = f 0 (X 0 omega) + (∫
    s in Set.Icc (0 : Real) (t : Real), fTime s (Xeps epsilon (Real.toNNReal s) omega) ∂volume) +
    (∫ z in Set.prod (Set.Icc (0 : Real) (t : Real)) {x : Real | epsilon < |x|}, (f z.1 (XepsLeft
    epsilon (Real.toNNReal z.1) omega + z.2) - f z.1 (XepsLeft epsilon (Real.toNNReal z.1) omega)
    - z.2 * fSpace z.1 (XepsLeft epsilon (Real.toNNReal z.1) omega)) ∂(N.N omega)) + x2Integral t
    omega + M t omega) := by
  intro Ω m P hP F X hLevy triplet hSigma hNoGaussian hTriplet hFiltration N
    Xleft hLeft hNLaw f fTime fSpace fSpace2 hTime hSpace hSpace2 hSmoothTime
    hSmoothSpace hJoint K hK hBound Xeps XepsLeft X2 hXepsInitial hXepsLeft
    hX2Representation hXepsRepresentation e he he1
  let I : NNReal → Ω → ℝ := fun t w =>
    triplet.drift * (∫ s in Icc (0 : ℝ) (t : ℝ), fSpace s (XepsLeft e s.toNNReal w)) +
      ∫ z in Icc (0 : ℝ) (t : ℝ) ×ˢ {x : ℝ | 1 ≤ |x|},
        z.2 * fSpace z.1 (XepsLeft e z.1.toNNReal w) ∂(N.N w)
  have hGrid := Kyprianou.Ch04.exercise45PhysicalLargeJumpGridV1
      P F X hLevy triplet hNoGaussian hTriplet hFiltration N Xleft hLeft hNLaw
      f fTime fSpace fSpace2 hTime hSpace hSpace2 hSmoothTime hSmoothSpace hJoint
      K hK hBound Xeps XepsLeft X2 hXepsInitial hXepsLeft hX2Representation
      hXepsRepresentation e he he1
  have hIto := Kyprianou.Ch04.exercise45PhysicalFiniteCutoffItoV1
      P F X hLevy triplet hNoGaussian hTriplet hFiltration N Xleft hLeft hNLaw
      f fTime fSpace fSpace2 hTime hSpace hSpace2 hSmoothTime hSmoothSpace hJoint
      K hK hBound Xeps XepsLeft X2 hXepsInitial hXepsLeft hX2Representation
      hXepsRepresentation e he he1
  exact ⟨I,hGrid,hIto⟩

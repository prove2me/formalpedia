-- Prove2me | solution 1 for Kyprianou.Ch07.centeredUnitBandTwoSidedVigonMomentComparisonV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T10:07:42.106159+00:00
-- url     : https://prove2.me/submissions/01736564-38d9-4bd2-8369-6e6632a29d84

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Theorems.hex_52.hex_47.Thm_Kyprianou_Ch06_compoundPoissonOpenUpperEntranceIsIrregularV1
import Theorems.hex_4e.hex_cd.Thm_Kyprianou_Ch06_WorkerA_positiveRegularityUBV
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Theorems.hex_e5.hex_25.Thm_Kyprianou_Ch07_actualUnkilledBoundedDualLadderRenewalPackageV1
import Theorems.hex_4d.hex_98.Thm_Kyprianou_Ch07_unitBoundedInverseVigonDriftMomentComparisonV1
import Theorems.hex_4b.hex_3d.Thm_gaussianTwoSidedCreepingForBothRegularLaddersV1
import Theorems.hex_d2.hex_fa.Thm_gaussianHighFrequencyCoefficientOfRealTripletV1
import Theorems.hex_ad.hex_99.Thm_Kyprianou_Ch07_killedHeightLaplaceExponentTruncatedMomentBoundsV1
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Theorems.hex_b0.hex_61.Thm_Kyprianou_Ch07_centeredUnitBandPureJumpFullyCompensatedExponentV1
import Theorems.hex_b2.hex_4d.Thm_Kyprianou_Ch07_integrableCenteredNoncompoundLevyUnboundedBothSidesV1
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_0f.hex_f6.Thm_realLevyTripletReflectedV1


open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch05 Filter
open scoped Topology
namespace Kyprianou.Ch07

private theorem completionTransportForFriendly
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : NNReal → Ω → ℝ) (b : ℝ) (σ : NNReal) (Pi : Measure ℝ)
    (hX : IsRealLevyProcess P X) (hT : IsLevyKhintchineTriplet P X b σ Pi)
    (hInt : Integrable (X 1) P) :
    let Y := fun (t : NNReal) (w : NullMeasurableSpace Ω P) => X t w
    IsRealLevyProcess P.completion Y ∧ IsLevyKhintchineTriplet P.completion Y b σ Pi ∧
    Integrable (Y 1) P.completion ∧
    (∫ w, Y 1 w ∂P.completion) = ∫ w, X 1 w ∂P := by
  dsimp only
  let j : NullMeasurableSpace Ω P → Ω := fun w => w
  have hj : Measurable j := fun _ hs => hs.nullMeasurableSet
  have hjmap : Measure.map j P.completion = P := by
    ext s hs
    rw [Measure.map_apply hj hs]
    rfl
  have hmeas {f : Ω → ℝ} (hf : Measurable f) :
      Measurable (fun (w : NullMeasurableSpace Ω P) => f w) := hf.comp hj
  have hmap {f : Ω → ℝ} (hf : Measurable f) :
      Measure.map (fun (w : NullMeasurableSpace Ω P) => f w) P.completion =
      Measure.map f P := by
    change Measure.map (f ∘ j) P.completion = _
    rw [← Measure.map_map hf hj, hjmap]
  have h_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : Ω → E} (hf : StronglyMeasurable f) :
      (∫ w : NullMeasurableSpace Ω P, f w ∂P.completion) = ∫ w, f w ∂P := by
    change (∫ w, f (j w) ∂P.completion) = _
    rw [← integral_map_of_stronglyMeasurable hj hf, hjmap]
  rcases hX with ⟨hm,h0,hs,hi,hcad⟩
  rcases hT with ⟨hPi0,hPi2,hPiInt,hChar⟩
  refine ⟨⟨fun t => hmeas (hm t), ?_, ?_, ?_, ?_⟩,
    ⟨hPi0,hPi2,hPiInt,?_⟩, ?_, h_integral (hm 1).stronglyMeasurable⟩
  · change ∀ᵐ w : Ω ∂P, X 0 w = 0
    exact h0
  · intro s t
    have hst : Measurable (fun w : Ω => X (s+t) w - X s w) := (hm (s+t)).sub (hm s)
    exact (hmap hst).trans ((hs s t).trans (hmap (hm t)).symm)
  · intro n times htimes A hA
    change P {w : Ω | ∀ i : Fin n, X (times i.succ) w - X (times i.castSucc) w ∈ A i} =
      ∏ i : Fin n, P {w : Ω | X (times i.succ) w - X (times i.castSucc) w ∈ A i}
    exact hi n times htimes A hA
  · change ∀ᵐ w : Ω ∂P, ∀ t : NNReal,
      ContinuousWithinAt (fun u : NNReal => X u w) (Ici t) t ∧
      (t = 0 ∨ ∃ x : ℝ, Filter.Tendsto (fun u : NNReal => X u w)
        (nhdsWithin t (Iio t)) (nhds x))
    exact hcad
  · intro t θ
    rw [h_integral (show StronglyMeasurable (fun w => Complex.exp (Complex.I *
      (↑(θ * X t w) : ℂ))) from (show Measurable _ by fun_prop).stronglyMeasurable)]
    exact hChar t θ
  · have hi' : Integrable (X 1) (Measure.map j P.completion) := hjmap.symm ▸ hInt
    exact hi'.comp_aemeasurable hj.aemeasurable

private theorem closedRegularAndNoncompoundOfPureJumpUBV
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (b : ℝ) (Pi : Measure ℝ)
    (hX : IsRealLevyProcess P X) (hT : IsLevyKhintchineTriplet P X b 0 Pi)
    (hUV : ¬ (∫⁻ x in {x : ℝ | |x| < 1}, ENNReal.ofReal |x| ∂Pi) < ⊤) :
    IsRegularFor P X 0 (Ici 0) ∧ ¬ IsCompoundPoissonProcess P X := by
  have habs : {x : ℝ | |x| < 1} = Ioo (-1:ℝ) 1 := by
    ext x
    simp only [mem_setOf_eq,mem_Ioo]
    exact abs_lt
  have ho := WorkerA.positiveRegularityUBV P X hX b 0 Pi hT
    (fun h => hUV (habs.symm ▸ h.2))
  refine ⟨?_,fun hc => ?_⟩
  · have hSet : {w | firstEntranceTime X 0 (Ioi 0) w = 0} ⊆
        {w | firstEntranceTime X 0 (Ici 0) w = 0} := by
      intro w hw
      have hm : firstEntranceTime X 0 (Ici 0) w ≤ firstEntranceTime X 0 (Ioi 0) w := by
        unfold firstEntranceTime
        apply sInf_le_sInf
        apply Set.image_mono
        intro t ht
        exact ⟨ht.1, show 0 ≤ 0 + X t w from le_of_lt (show 0 < 0 + X t w from ht.2)⟩
      exact le_antisymm (hm.trans_eq hw) bot_le
    unfold IsRegularFor at ho ⊢
    apply le_antisymm
    · exact (measure_mono (subset_univ _)).trans_eq measure_univ
    ·
      calc
        1 = P {w | firstEntranceTime X 0 (Ioi 0) w = 0} := ho.symm
        _ ≤ P {w | firstEntranceTime X 0 (Ici 0) w = 0} := measure_mono hSet
  · have hi := compoundPoissonOpenUpperEntranceIsIrregularV1 P X hX hc
    unfold IsIrregularFor at hi
    unfold IsRegularFor at ho
    exact zero_ne_one (hi.symm.trans ho)

private theorem sigmaFiniteOfPositiveFiniteWeight (M : Measure ℝ) (f : ℝ → ENNReal)
    (hm : Measurable f) (h0 : ∀ᵐ x ∂M, f x ≠ 0) (ht : ∀ᵐ x ∂M, f x ≠ ⊤)
    (hi : (∫⁻ x, f x ∂M) < ⊤) : SigmaFinite M := by
  letI := isFiniteMeasure_withDensity hi.ne
  have he : ∀ᵐ x ∂M.withDensity f, (f x)⁻¹ ≠ ⊤ :=
    (withDensity_absolutelyContinuous M f).ae_le (h0.mono fun _ hz => ENNReal.inv_ne_top.mpr hz)
  rw [← withDensity_inv_same hm h0 ht]
  exact SigmaFinite.withDensity_of_ne_top he

theorem _root_.solution
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → Real)
    (b : Real) (Pi : Measure Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNC : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hT : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b 0 Pi)
    (hUV : ¬ ((∫⁻ x : ℝ in {x | |x| < 1}, ENNReal.ofReal |x| ∂Pi) < ⊤))
    (hSupp : Pi (Icc (-1) 1)ᶜ = 0)
    (hInt : Integrable (X 1) P) (hMean : (∫ w, X 1 w ∂P) = 0) :
    let PiD := Pi.map (fun z : ℝ => -z)
    let c := ENNReal.ofReal ((1/2-Real.exp (-1))/4)
    let C := ENNReal.ofReal (2*Real.exp 1)
    ∃ (Aplus Aminus : ℝ → ℝ) (d e : ℝ),
      0 ≤ d ∧ 0 ≤ e ∧ d*e = 0 ∧
      (0 < creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) 1 ↔ 0 < d) ∧
      Monotone Aplus ∧ Monotone Aminus ∧
      (∀ x : ℝ, 0 < x → d ≤ Aplus x ∧ e ≤ Aminus x ∧ 0 < Aplus x ∧ 0 < Aminus x) ∧
      ∀ x : ℝ, 0 ≤ x →
        let Jp := ∫⁻ t in Ioc 0 1, ENNReal.ofReal (t * min x t / Aminus t) ∂Pi
        let Jn := ∫⁻ t in Ioc 0 1, ENNReal.ofReal (t * min x t / Aplus t) ∂PiD
        ENNReal.ofReal d + c*Jp ≤ ENNReal.ofReal (Aplus x) ∧
        ENNReal.ofReal (Aplus x) ≤ ENNReal.ofReal d + C*Jp ∧
        ENNReal.ofReal e + c*Jn ≤ ENNReal.ofReal (Aminus x) ∧
        ENNReal.ofReal (Aminus x) ≤ ENNReal.ofReal e + C*Jn := by
  let Q := P.completion
  let Y (t : NNReal) (w : NullMeasurableSpace Ω P) := X t w
  haveI : IsProbabilityMeasure Q := ⟨show P univ = 1 from measure_univ⟩
  obtain ⟨hY,hTY,hYInt,hYMean⟩ := completionTransportForFriendly P X b 0 Pi hX hT hInt
  rw [hMean] at hYMean
  let Z (t : NNReal) (w : NullMeasurableSpace Ω P) := -Y t w
  let PiD := Pi.map (fun z : ℝ => -z)
  have hZ : IsRealLevyProcess Q Z := realLevyProcessNegation Q Y hY
  have hTZ : IsLevyKhintchineTriplet Q Z (-b) 0 PiD :=
    (realLevyTripletReflectedV1 Q Y b 0 Pi hTY).1
  have hUVD : ¬ (∫⁻ z in {z : ℝ | |z| < 1}, ENNReal.ofReal |z| ∂PiD) < ⊤ := by
    have hs : MeasurableSet {z : ℝ | |z| < 1} :=
      measurableSet_lt (by fun_prop) measurable_const
    rw [← lintegral_indicator hs] at hUV ⊢
    have ha : Measurable (fun z : ℝ => ENNReal.ofReal |z|) := by fun_prop
    change ¬ (∫⁻ z, {z : ℝ | |z| < 1}.indicator (fun z => ENNReal.ofReal |z|) z
      ∂Pi.map (fun z : ℝ => -z)) < ⊤
    rw [lintegral_map (ha.indicator hs) measurable_neg]
    simpa only [Set.indicator, Set.mem_setOf_eq, abs_neg] using hUV
  obtain ⟨hU,hNC⟩ := closedRegularAndNoncompoundOfPureJumpUBV Q Y b Pi hY hTY hUV
  obtain ⟨hD,hND⟩ := closedRegularAndNoncompoundOfPureJumpUBV Q Z (-b) PiD hZ hTZ hUVD
  have hS : Pi (Ioi 1) = 0 := measure_mono_null (by intro x hx; simp only [mem_compl_iff,mem_Icc]; exact fun h => not_lt_of_ge h.2 hx) hSupp
  have hSD : PiD (Ioi 1) = 0 := by
    change (Pi.map (fun z : ℝ => -z)) (Ioi 1) = 0
    rw [Measure.map_apply measurable_neg measurableSet_Ioi]
    apply measure_mono_null _ hSupp
    intro x hx
    change 1 < -x at hx
    exact fun h => by have hl := h.1; linarith
  obtain ⟨hUn,hUnD⟩ := integrableCenteredNoncompoundLevyUnboundedBothSidesV1 Q Y hY hNC hYInt hYMean
  obtain ⟨hPi2,hK⟩ := centeredUnitBandPureJumpFullyCompensatedExponentV1 Q Y b Pi hY hTY hSupp hYMean
  let ψ (θ : ℝ) := -(∫ z, (Complex.exp (Complex.I * (↑(θ*z):ℂ))-1-
    Complex.I * (↑(θ*z):ℂ)) ∂Pi)
  have hψ (t : NNReal) (θ : ℝ) :
      (∫ w, Complex.exp (Complex.I * ((θ*Y t w : ℝ) : ℂ)) ∂Q) =
        Complex.exp (-((t:ℝ):ℂ)*ψ θ) := by
    simpa only [ψ, mul_neg,neg_mul,neg_neg] using (hK θ).2 t

  obtain ⟨d,e,ν,μ,U,W,φ,χ,hν,hμ,mν,mμ,_,_,hC,hCD,hφ,hχ,hUS,hWS,hLU,hLW,_,_,hV,hVD⟩ :=
    actualUnkilledBoundedDualLadderRenewalPackageV1 Q Y ψ b (-b) 0 Pi PiD hY hNC hND
      hU hD hTY hTZ hS hSD hUn hUnD hψ
  have hLim := gaussianHighFrequencyCoefficientOfRealTripletV1 Q Y b 0 Pi ψ hTY hψ
  have hAbs : Tendsto (fun θ : ℝ => θ) atTop (comap (fun θ : ℝ => |θ|) atTop) := by
    apply tendsto_comap_iff.mpr
    apply tendsto_atTop.mpr
    intro x
    filter_upwards [eventually_ge_atTop (max x 0)] with θ hθ
    change x ≤ |θ|
    rw [abs_of_nonneg ((le_max_right x 0).trans hθ)]
    exact (le_max_left x 0).trans hθ
  have hBoth := gaussianTwoSidedCreepingForBothRegularLaddersV1 Q Y ψ 0 hY hNC hND hU hD hψ (hLim.comp hAbs)
  have hProd : d*e=0 := by
    by_contra hn
    have hd : 0 < d := lt_of_le_of_ne hν.2.1 (fun hd => hn (by rw [← hd,zero_mul]))
    have he : 0 < e := lt_of_le_of_ne hμ.2.1 (fun he => hn (by rw [← he,mul_zero]))
    exact (lt_irrefl (0 : NNReal)) (hBoth.mp ⟨hC.mpr hd,hCD.mpr he⟩)
  have hSF (M : Measure ℝ) (hn : M {0} = 0)
      (hf : (∫⁻ z : ℝ, ENNReal.ofReal (min 1 (z^2)) ∂M) < ⊤) : SigmaFinite M := by
    apply sigmaFiniteOfPositiveFiniteWeight M _ (by fun_prop) _ _ hf
    have hne : ∀ᵐ z ∂M, z ≠ 0 := by rw [ae_iff]; simpa using hn
    · exact hne.mono fun z hz => (ENNReal.ofReal_pos.mpr (lt_min zero_lt_one (sq_pos_of_ne_zero hz))).ne'
    · exact ae_of_all _ fun _ => ENNReal.ofReal_ne_top
  letI : SigmaFinite Pi := hSF Pi hTY.1 hTY.2.1
  letI : SigmaFinite PiD := hSF PiD hTZ.1 hTZ.2.1
  let A (a : ℝ) (M : Measure ℝ) (x : ℝ) := a + ∫ z in Ioi 0, min (max x 0) z ∂M
  have hInt (M : Measure ℝ) (hMom : (∫⁻ z in Ioi 0, ENNReal.ofReal z ∂M) < ⊤) (x : ℝ) :
      Integrable (fun z : ℝ => min (max x 0) z) (M.restrict (Ioi 0)) := by
    refine ⟨(show Measurable fun z : ℝ => min (max x 0) z by fun_prop).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal ((ae_restrict_mem measurableSet_Ioi).mono
        fun z hz => le_min (le_max_right _ _) (le_of_lt hz))).2 ?_⟩
    exact lt_of_le_of_lt (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (min_le_right _ _)) hMom
  have hMono (a : ℝ) (M : Measure ℝ) (hMom : (∫⁻ z in Ioi 0, ENNReal.ofReal z ∂M) < ⊤) :
      Monotone (A a M) := fun x y hxy => add_le_add_right (integral_mono
        (hInt M hMom x) (hInt M hMom y) fun z => min_le_min (max_le_max_right _ hxy) le_rfl) _
  have hPos (a : ℝ) (M : Measure ℝ) (f : ℝ → ℝ)
      (hT : IsKilledLaplaceTriplet 0 a M f) (hp : ∀ q : ℝ, 0 < q → 0 < f q)
      (x : ℝ) (hx : 0 < x) : 0 < A a M x := by
    have hh := (killedHeightLaplaceExponentTruncatedMomentBoundsV1 a M f hT x⁻¹ (inv_pos.mpr hx)).2.1
    have h' : 0 < x⁻¹ * A a M x := (hp _ (inv_pos.mpr hx)).trans_le
      (by simpa only [A,inv_inv,max_eq_left hx.le] using hh)
    exact (mul_pos_iff.mp h').elim And.right (fun h => False.elim ((not_lt_of_ge (inv_nonneg.mpr hx.le)) h.1))
  have hLe (a : ℝ) (M : Measure ℝ) (x : ℝ) : a ≤ A a M x := by
    apply le_add_of_nonneg_right
    exact integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioi).mono
      fun z hz => le_min (le_max_right _ _) (le_of_lt hz))
  refine ⟨A d ν,A e μ,d,e,hν.2.1,hμ.2.1,hProd,hC,hMono d ν mν,hMono e μ mμ,?_,?_⟩
  · intro x hx
    exact ⟨hLe d ν x,hLe e μ x,hPos d ν φ hν hφ x hx,hPos e μ χ hμ hχ x hx⟩
  · intro x hx
    obtain ⟨hp1,hp2⟩ := unitBoundedInverseVigonDriftMomentComparisonV1 Pi ν μ W d e φ χ
      hν hμ mν mμ hχ hWS hLW hS hV x hx
    obtain ⟨hn1,hn2⟩ := unitBoundedInverseVigonDriftMomentComparisonV1 PiD μ ν U e d χ φ
      hμ hν mμ mν hφ hUS hLU hSD hVD x hx
    exact ⟨hp1,hp2,hn1,hn2⟩
end Kyprianou.Ch07

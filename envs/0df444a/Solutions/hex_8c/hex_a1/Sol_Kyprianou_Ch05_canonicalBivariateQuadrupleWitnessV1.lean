-- Prove2me | solution 1 for Kyprianou.Ch05.canonicalBivariateQuadrupleWitnessV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T10:08:54.800529+00:00
-- url     : https://prove2.me/submissions/40fdc1dd-a03f-49fe-bd93-c89aa6d28e43

import Theorems.hex_e9.hex_f4.Thm_Kyprianou_Ch05_canonicalBivariatePoissonProjectionLinearV1
import Theorems.hex_bc.hex_ac.Thm_Kyprianou_Ch05_canonicalPositivePoissonStationaryIncrementsV1WeightedV1
import Theorems.hex_6f.hex_94.Thm_Kyprianou_Ch05_pairStationaryOfProjectionStationarityV1
import Theorems.hex_7b.hex_75.Thm_Kyprianou_Ch05_canonicalBivariatePoissonMarginalsV1
import Theorems.hex_73.hex_71.Thm_Kyprianou_Ch05_killedBivariatePassageDiscountedPathFunctionalV1
import Theorems.hex_8c.hex_37.Thm_Kyprianou_Ch05_bivariateWholePathAEMeasurableV1
import Theorems.hex_a7.hex_62.Thm_Kyprianou_Ch05_bivariateMarkedPoissonJumpHorizonV1
import Theorems.hex_54.hex_da.Thm_Kyprianou_Ch05_canonicalBivariatePoissonMarkJumpV1
import Theorems.hex_7c.hex_48.Thm_Kyprianou_Ch05_canonicalPositivePoissonNoFixedJumpV1WeightedV1
import Theorems.hex_da.hex_4b.Thm_Kyprianou_Ch05_bivariateKernelOccupationTransferV1
import Theorems.hex_46.hex_a6.Thm_Kyprianou_Ch05_bivariateTruncatedProjectionIntegrableV1
import Theorems.hex_02.hex_59.Thm_Kyprianou_Ch05_positivePoissonStripMeasurableAmbientV1WeightedV1
import Theorems.hex_be.hex_21.Thm_Kyprianou_Ch05_canonicalPositivePoissonCadlagMonotoneV1WeightedV1
import Theorems.hex_d1.hex_40.Thm_Kyprianou_Ch05_canonicalPositivePoissonPathAdaptedV1WeightedV1
import Theorems.hex_37.hex_99.Thm_Kyprianou_Ch05_rawPredictableLeftVersionPositiveV1
import Theorems.hex_8b.hex_ad.Thm_AvramDividend_Classical_ripple_predictable_le_ambient_product
import Theorems.hex_ee.hex_04.Thm_Kyprianou_Ch05_predictableMarkedBivariateCrossingV1
import Theorems.hex_32.hex_38.Thm_Kyprianou_Ch05_pairWholePathLawEqOfMarginalsV1
import Theorems.hex_d7.hex_8b.Thm_Kyprianou_Ch05_commonPoissonPairIndependentIncrementsV1
import Theorems.hex_06.hex_83.Thm_Kyprianou_Ch05_bivariateOccupationHorizonV1
import Theorems.hex_69.hex_e6.Thm_Kyprianou_Ch05_positivePoissonDistinctActiveTimesV1GenericV1
import Theorems.hex_b6.hex_12.Thm_Kyprianou_Ch02_levyCoordinateAEMeasurableV1
import Definitions.hex_fb.hex_2b.Def_Kyprianou_Ch03_IsSubordinator
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_de.hex_e2.Def_Kyprianou_Ch05_BivariateKilledSubordinator
import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical

section
open Complex
private theorem stationaryWitnessAux
    {Λ : Type} [MeasurableSpace Λ] (Q : Measure Λ) [IsProbabilityMeasure Q]
    (Pi : Measure (ℝ × ℝ)) [SigmaFinite Pi]
    (K : ℕ → Λ → ℕ) (Z : ℕ → ℕ → Λ → ℝ × (ℝ × ℝ))
    (hd : IsPoissonPointFamily K Z ((volume : Measure ℝ).prod Pi) Q)
    (hs : Pi ((Ici (0 : ℝ)) ×ˢ (Ici (0 : ℝ)))ᶜ = 0)
    (hi : (∫⁻ z, ENNReal.ofReal (min (1 : ℝ) (z.1+z.2)) ∂Pi) < ⊤)
    (d e : ℝ) (hd0 : 0 ≤ d) (he0 : 0 ≤ e) :
    let C := fun (q : ℝ × ℝ → ℝ) (c : ℝ) (t : NNReal) (w : Λ) =>
      c*(t : ℝ) + (∫⁻ z in Ioc (0 : ℝ) (t : ℝ) ×ˢ {y | 0 < q y},
        ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)).toReal
    ∀ s t : NNReal, Q.map (fun w => (C Prod.fst d (s+t) w-C Prod.fst d s w,
      C Prod.snd e (s+t) w-C Prod.snd e s w)) =
      Q.map (fun w => (C Prod.fst d t w,C Prod.snd e t w)) := by
  dsimp only
  let C := fun (q : ℝ × ℝ → ℝ) (c : ℝ) (t : NNReal) (w : Λ) =>
    c*(t : ℝ) + (∫⁻ z in Ioc (0 : ℝ) (t : ℝ) ×ˢ {y | 0 < q y},
      ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)).toReal
  have hi1 : Integrable (fun z : ℝ × ℝ => min (1 : ℝ) |z.1|) Pi := by
    simpa using bivariateTruncatedProjectionIntegrableV1 Pi hs hi 1 0 zero_le_one le_rfl
  have hi2 : Integrable (fun z : ℝ × ℝ => min (1 : ℝ) |z.2|) Pi := by
    simpa using bivariateTruncatedProjectionIntegrableV1 Pi hs hi 0 1 le_rfl zero_le_one
  have hm (q : ℝ × ℝ → ℝ) (hq : Measurable q)
      (hqint : Integrable (fun z => min (1 : ℝ) |q z|) Pi) (c : ℝ) (t : NNReal) :
      Measurable (C q c t) :=
    (positivePoissonStripMeasurableAmbientV1WeightedV1 q hq Q Pi K Z hd hqint 0 t).const_add _
  have hmX : ∀ t, AEMeasurable (C Prod.fst d t) Q := fun t => (hm _ measurable_fst hi1 d t).aemeasurable
  have hmY : ∀ t, AEMeasurable (C Prod.snd e t) Q := fun t => (hm _ measurable_snd hi2 e t).aemeasurable
  have hmonoX := (canonicalPositivePoissonCadlagMonotoneV1WeightedV1 Prod.fst measurable_fst Q Pi K Z hd hi1 d hd0).mono (fun w h => h.1)
  have hmonoY := (canonicalPositivePoissonCadlagMonotoneV1WeightedV1 Prod.snd measurable_snd Q Pi K Z hd hi2 e he0).mono (fun w h => h.1)
  apply pairStationaryOfProjectionStationarityV1 Q (C Prod.fst d) (C Prod.snd e) hmX hmY hmonoX hmonoY
  intro s t a b ha hb u
  let q : ℝ × ℝ → ℝ := fun z => a*z.1+b*z.2
  have hq : Measurable q := by fun_prop
  have hqi := bivariateTruncatedProjectionIntegrableV1 Pi hs hi a b ha.le hb.le
  let I := fun w => (C Prod.fst d (s+t) w-C Prod.fst d s w,C Prod.snd e (s+t) w-C Prod.snd e s w)
  let J := fun w => (C Prod.fst d t w,C Prod.snd e t w)
  have hI : AEMeasurable I Q := ((hmX (s+t)).sub (hmX s)).prodMk ((hmY (s+t)).sub (hmY s))
  have hJ : AEMeasurable J Q := (hmX t).prodMk (hmY t)
  change charFun ((Q.map I).map q) u = charFun ((Q.map J).map q) u
  rw [AEMeasurable.map_map_of_aemeasurable hq.aemeasurable hI,
      AEMeasurable.map_map_of_aemeasurable hq.aemeasurable hJ]
  have hlin := canonicalBivariatePoissonProjectionLinearV1 Q Pi K Z hd hs hi d e a b ha.le hb.le
  have hleft : q ∘ I =ᵐ[Q] (fun w => C q (a*d+b*e) (s+t) w-C q (a*d+b*e) s w) := by
    filter_upwards [hlin] with w hw
    change a*(C Prod.fst d (s+t) w-C Prod.fst d s w)+b*(C Prod.snd e (s+t) w-C Prod.snd e s w) = _
    change ∀ t, C q (a*d+b*e) t w = a*C Prod.fst d t w+b*C Prod.snd e t w at hw
    rw [hw (s+t),hw s]
    ring
  have hright : q ∘ J =ᵐ[Q] C q (a*d+b*e) t := by
    filter_upwards [hlin] with w hw
    exact (hw t).symm
  rw [Measure.map_congr hleft,Measure.map_congr hright]
  have hstat := canonicalPositivePoissonStationaryIncrementsV1WeightedV1 q hq Q Pi K Z hd hqi (a*d+b*e) s t
  have heq := hstat.map_eq
  change Q.map (fun w => C q (a*d+b*e) (s+t) w-C q (a*d+b*e) s w) =
    Q.map (fun w => C q (a*d+b*e) t w-C q (a*d+b*e) 0 w) at heq
  have hz : ∀ w, C q (a*d+b*e) 0 w = 0 := by intro w; simp [C]
  simp only [hz,sub_zero] at heq
  rw [heq]

end

set_option maxHeartbeats 1000000 in
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X Y Xleft Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (eta dX dY : Real)
    (Pi U : Measure (Real × Real))
    (hBivariate : IsKilledBivariateSubordinator P X Y death eta dX dY Pi)
    (hJointStationary : ∀ s t : NNReal,
      P.map (fun omega : Omega =>
        (X (s+t) omega - X s omega, Y (s+t) omega - Y s omega)) =
      P.map (fun omega : Omega => (X t omega, Y t omega)))
    (hJointIndependent : ∀ (n : Nat) (times : Fin (n+1) → NNReal),
      Monotone times →
      iIndepFun (fun i : Fin n => fun omega : Omega =>
        (X (times i.succ) omega - X (times i.castSucc) omega,
         Y (times i.succ) omega - Y (times i.castSucc) omega)) P)
    (hNoZeroMark : Pi {((0 : Real), (0 : Real))} = 0)
    (hPotential : IsBivariateKilledPotential P X Y death U)
    (hLeftX : IsLeftLimitVersion P X Xleft)
    (hLeftY : IsLeftLimitVersion P Y Yleft)
    [SigmaFinite Pi]
    {Lambda : Type} [MeasurableSpace Lambda]
    (Q : Measure Lambda) [IsProbabilityMeasure Q]
    (K : ℕ → Lambda → ℕ) (Z : ℕ → ℕ → Lambda → ℝ × (ℝ × ℝ))
    (hd : IsPoissonPointFamily K Z ((volume : Measure ℝ).prod Pi) Q)
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0,0,0} Q Pi)
    (hN : ∀ w, N.N w = (poissonRandomMeasure K Z w).restrict (Ici (0 : ℝ) ×ˢ univ))
    (F : Filtration NNReal inferInstance)
    (hF : ∀ t : NNReal, F t = prmEvalSigma K Z ((volume : Measure ℝ).prod Pi)
      (Iic (t : ℝ) ×ˢ univ))
    (x : Real) (hx : 0 < x) (T S B A : Set Real)
    (hT : MeasurableSet T) (hS : MeasurableSet S)
    (hB : MeasurableSet B) (hA : MeasurableSet A)
    (hTp : T ⊆ Ici (0 : Real)) (hSp : S ⊆ Ici (0 : Real))
    (hBp : B ⊆ Icc (0 : Real) x) (hAp : A ⊆ Ioi (0 : Real)) :
    ∃ psi : ℝ → (ℝ × ℝ) → Lambda → ENNReal,
      Measurable[F.predictable.prod inferInstance]
        (fun z : (NNReal × Lambda) × (ℝ × ℝ) => psi (z.1.1 : ℝ) z.2 z.1.2) ∧
      Tendsto (fun n : ℕ => ∫⁻ w, ∫⁻ z in Icc (0 : ℝ) (n : ℝ) ×ˢ univ,
        psi z.1 z.2 w ∂(N.N w) ∂Q) atTop (nhds (P {omega : Omega |
        PassageFinite Y death x omega ∧
        (X (passageFiniteTime Y death x omega) omega -
          Xleft (passageFiniteTime Y death x omega) omega) ∈ T ∧
        Xleft (passageFiniteTime Y death x omega) omega ∈ S ∧
        (x - Yleft (passageFiniteTime Y death x omega) omega) ∈ B ∧
        (Y (passageFiniteTime Y death x omega) omega-x) ∈ A})) ∧
      Tendsto (fun n : ℕ => ∫⁻ w, ∫⁻ t in Icc (0 : ℝ) (n : ℝ),
        ∫⁻ z, psi t z w ∂Pi ∂volume ∂Q) atTop (nhds (bivariateQuadrupleKernel U Pi x T S B A)) := by
  classical
  have hb := hBivariate
  obtain ⟨_,_,heta,hdx,hdy,_,_,_,_,hs,hi,_⟩ := hb
  let C := fun (q : ℝ × ℝ → ℝ) (c : ℝ) (t : NNReal) (w : Lambda) =>
    c*(t : ℝ) + (∫⁻ z in Ioc (0 : ℝ) (t : ℝ) ×ˢ {y | 0 < q y},
      ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)).toReal
  let CX := C Prod.fst dX
  let CY := C Prod.snd dY
  have hi1 : Integrable (fun z : ℝ × ℝ => min (1 : ℝ) |z.1|) Pi := by
    simpa using bivariateTruncatedProjectionIntegrableV1 Pi hs hi 1 0 zero_le_one le_rfl
  have hi2 : Integrable (fun z : ℝ × ℝ => min (1 : ℝ) |z.2|) Pi := by
    simpa using bivariateTruncatedProjectionIntegrableV1 Pi hs hi 0 1 le_rfl zero_le_one
  have hmX (t : NNReal) : Measurable (CX t) :=
    (positivePoissonStripMeasurableAmbientV1WeightedV1 Prod.fst measurable_fst Q Pi K Z hd hi1 0 t).const_add _
  have hmY (t : NNReal) : Measurable (CY t) :=
    (positivePoissonStripMeasurableAmbientV1WeightedV1 Prod.snd measurable_snd Q Pi K Z hd hi2 0 t).const_add _
  have hzeroX (w : Lambda) : CX 0 w = 0 := by simp [CX,C]
  have hzeroY (w : Lambda) : CY 0 w = 0 := by simp [CY,C]
  have hregX := canonicalPositivePoissonCadlagMonotoneV1WeightedV1 Prod.fst measurable_fst Q Pi K Z hd hi1 dX hdx
  have hregY := canonicalPositivePoissonCadlagMonotoneV1WeightedV1 Prod.snd measurable_snd Q Pi K Z hd hi2 dY hdy
  have hadX : Adapted F CX := canonicalPositivePoissonPathAdaptedV1WeightedV1 Prod.fst measurable_fst Pi K Z F hF dX
  have hadY : Adapted F CY := canonicalPositivePoissonPathAdaptedV1WeightedV1 Prod.snd measurable_snd Pi K Z F hF dY
  obtain ⟨V,hV,hVL⟩ := rawPredictableLeftVersionPositiveV1 Q F CX hadX
    (hregX.mono (fun w h => ⟨h.1,hzeroX w⟩))
  obtain ⟨W,hW,hWL⟩ := rawPredictableLeftVersionPositiveV1 Q F CY hadY
    (hregY.mono (fun w h => ⟨h.1,hzeroY w⟩))
  have hVa : Measurable (Function.uncurry V) :=
    hV.mono (AvramDividend.Classical.ripple_predictable_le_ambient_product F) le_rfl
  have hWa : Measurable (Function.uncurry W) :=
    hW.mono (AvramDividend.Classical.ripple_predictable_le_ambient_product F) le_rfl
  let psi := fun (s : ℝ) (z : ℝ × ℝ) (w : Lambda) =>
    if 0 < s ∧ z.1 ∈ T ∧ V s.toNNReal w ∈ S ∧
      x-W s.toNNReal w ∈ B ∧ W s.toNNReal w+z.2-x ∈ A ∧
      W s.toNNReal w ≤ x ∧ x < W s.toNNReal w+z.2
    then ENNReal.ofReal (Real.exp (-eta*s)) else 0
  have hLaw : ∀ t, P.map (fun w => (X t w,Y t w)) = Q.map (fun w => (CX t w,CY t w)) :=
    canonicalBivariatePoissonMarginalsV1 P Q X Y death eta dX dY Pi hBivariate K Z hd
  refine ⟨psi,predictableMarkedBivariateCrossingV1 F V W hV hW eta x T S B A hT hS hB hA,?_,?_⟩
  · obtain ⟨H,hHm,hProb,hH⟩ := killedBivariatePassageDiscountedPathFunctionalV1 P X Y Xleft Yleft death eta dX dY Pi hBivariate hLeftX hLeftY x hx T S B A hT hS hB hA hBp hAp
    have hpath : P.map (fun w t => (X t w,Y t w)) = Q.map (fun w t => (CX t w,CY t w)) := by
      apply pairWholePathLawEqOfMarginalsV1 P Q (fun t w => (X t w,Y t w)) (fun t w => (CX t w,CY t w))
      · intro t
        exact (Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P X hBivariate.1.1 t).prodMk (Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P Y hBivariate.2.1.1 t)
      · exact fun t => ((hmX t).prodMk (hmY t)).aemeasurable
      · funext w
        simp [congrFun hBivariate.1.1.start_zero w,congrFun hBivariate.2.1.1.start_zero w]
      · funext w
        simp [hzeroX,hzeroY]
      · exact hJointStationary
      · exact stationaryWitnessAux Q Pi K Z hd hs hi dX dY hdx hdy
      · exact hJointIndependent
      · exact commonPoissonPairIndependentIncrementsV1 Prod.fst Prod.snd measurable_fst measurable_snd Q Pi K Z hd hi1 hi2 dX dY
      · exact hLaw
      · exact bivariateWholePathAEMeasurableV1 P X Y hBivariate.1.1 hBivariate.2.1.1
      · exact (measurable_pi_iff.mpr (fun t => (hmX t).prodMk (hmY t))).aemeasurable
    rw [hProb,hpath]
    apply bivariateMarkedPoissonJumpHorizonV1 Q Pi K Z hd N hN CX CY V W hmX hmY hVa hWa
    · filter_upwards [hVL,hWL] with w hv hw
      exact fun t ht => ⟨hv t ht,hw t ht⟩
    · filter_upwards [hregX,hregY] with w h1 h2
      exact ⟨h1.1,h2.1,hzeroY w,fun t => (h1.2 t).1,fun t => (h2.2 t).1⟩
    · exact positivePoissonDistinctActiveTimesV1GenericV1 Q Pi K Z hd
    · exact canonicalBivariatePoissonMarkJumpV1 Q Pi K Z hd hs hi dX dY hdx hdy
    · exact hT
    · exact hS
    · exact hB
    · exact hA
    · exact hBp
    · exact hHm
    · exact hH
  · let U0 : NNReal → Lambda → ℝ × ℝ := fun t w => (V t w,W t w)
    let U1 : NNReal → Lambda → ℝ × ℝ := fun t w => (CX t w,CY t w)
    have hU0 : Measurable (Function.uncurry U0) := hVa.prodMk hWa
    have hU1 (t : NNReal) : Measurable (U1 t) := (hmX t).prodMk (hmY t)
    have he (t : NNReal) (ht : 0 < t) : U0 t =ᵐ[Q] U1 t := by
      filter_upwards [hVL,hWL,
        canonicalPositivePoissonNoFixedJumpV1WeightedV1 Prod.fst measurable_fst Q Pi K Z hd hi1 dX hdx t ht,
        canonicalPositivePoissonNoFixedJumpV1WeightedV1 Prod.snd measurable_snd Q Pi K Z hd hi2 dY hdy t ht] with w hv hw hx hy
      exact Prod.ext ((hv t ht).trans hx) ((hw t ht).trans hy)
    rw [bivariateKernelOccupationTransferV1 P Q X Y U1 death eta dX dY Pi U hBivariate hPotential hU1 hLaw x T S B A hT hS hB hA]
    have h := bivariateOccupationHorizonV1 Q Pi U0 U1 hU0 hU1 he eta x T S B A hT hS hB hA
    convert h using 2
    apply lintegral_congr
    intro w
    apply lintegral_congr
    intro t
    by_cases ht : 0 < t
    · simp only [ht,true_and,if_true,psi,U0]
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro z
      split_ifs <;> simp
    · simp [psi,ht]

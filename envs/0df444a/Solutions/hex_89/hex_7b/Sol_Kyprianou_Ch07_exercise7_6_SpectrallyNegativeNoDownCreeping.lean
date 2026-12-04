-- Prove2me | solution 1 for Kyprianou.Ch07.exercise7_6_SpectrallyNegativeNoDownCreeping
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:30:40.05829+00:00
-- url     : https://prove2.me/submissions/933fda56-09a9-42a5-8403-afe4b97dc1f2

import Mathlib.Tactic
import Theorems.hex_54.hex_7b.Thm_Kyprianou_Ch06_WorkerC_nonpositiveLevyAntitone
import Theorems.hex_bb.hex_78.Thm_completedNaturalFiltrationFutureRectanglesV1
import Theorems.hex_20.hex_e8.Thm_Kyprianou_Ch03_completedNaturalFiltrationExistsV1
import Theorems.hex_31.hex_9c.Thm_Kyprianou_Ch03_completedNaturalCoordinateAdaptedV1
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Theorems.hex_4b.hex_3d.Thm_gaussianTwoSidedCreepingForBothRegularLaddersV1
import Theorems.hex_d2.hex_fa.Thm_gaussianHighFrequencyCoefficientOfRealTripletV1
import Theorems.hex_0f.hex_f6.Thm_realLevyTripletReflectedV1
import Theorems.hex_e2.hex_f1.Thm_Kyprianou_Ch06_positiveHalfLineRegularityClassification
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_d9.hex_d7.Thm_Kyprianou_Ch06_Bridges_spectrallyNegativeSourceToAvram
import Theorems.hex_16.hex_32.Thm_Kyprianou_Ch03_firstPassage_creepingOnFiniteHit
import Theorems.hex_f6.hex_0d.Thm_Kyprianou_Ch05_unkilledStrictUpcrossing_eq_firstHittingTime
import Theorems.hex_c6.hex_d0.Thm_Kyprianou_Ch07_exercise7_6_GaussianAndTwoSidedCreeping
open MeasureTheory Filter Set ProbabilityTheory Kyprianou.Ch05 Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem realLevyProcessPullsBackAlongMeasurePreservingV1
    {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (P : Measure Omega) (Q : Measure E)
    (pi : E → Omega) (hpi : MeasurePreserving pi Q P)
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X) :
    IsRealLevyProcess Q (fun t z => X t (pi z)) := by
  obtain ⟨hm,h0,hS,hI,hPath⟩ := hX
  have hae (p : Omega → Prop) (hh : ∀ᵐ w ∂P, p w) : ∀ᵐ z ∂Q, p (pi z) := by
    rw [ae_iff] at hh ⊢
    obtain ⟨N,hN,hmN,hz⟩ := exists_measurable_superset_of_null hh
    apply measure_mono_null (preimage_mono hN)
    rw [← Measure.map_apply hpi.measurable hmN,hpi.map_eq,hz]
  have hme (B : Set Omega) (hB : MeasurableSet B) : Q (pi ⁻¹' B) = P B := by
    rw [← Measure.map_apply hpi.measurable hB,hpi.map_eq]
  refine ⟨fun t => (hm t).comp hpi.measurable,hae _ h0,?_,?_,hae _ hPath⟩
  · intro s t
    have hDelta : Measurable (fun w => X (s+t) w - X s w) := (hm _).sub (hm _)
    change Measure.map ((fun w => X (s+t) w - X s w) ∘ pi) Q =
      Measure.map (X t ∘ pi) Q
    rw [← Measure.map_map hDelta hpi.measurable,← Measure.map_map (hm t) hpi.measurable,hpi.map_eq]
    exact hS s t
  · intro n times htimes A hA
    let D (i : Fin n) (w : Omega) := X (times i.succ) w-X (times i.castSucc) w
    have hD (i : Fin n) : Measurable (D i) := (hm _).sub (hm _)
    have hAll : MeasurableSet {w | ∀ i : Fin n, D i w ∈ A i} := by
      rw [show {w | ∀ i : Fin n, D i w ∈ A i} = ⋂ i : Fin n, (D i) ⁻¹' A i from by ext w; simp]
      exact MeasurableSet.iInter fun i => hD i (hA i)
    change Q (pi ⁻¹' {w | ∀ i : Fin n, D i w ∈ A i}) =
      ∏ i : Fin n, Q (pi ⁻¹' (D i ⁻¹' A i))
    rw [hme _ hAll]
    simp_rw [hme _ (hD _ (hA _))]
    exact hI n times htimes A hA

private theorem bochnerIntegralPreservedByCompletionV1
    {Omega E : Type} [m : MeasurableSpace Omega]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (P : Measure Omega) (f : Omega → E) :
    (∫ w : NullMeasurableSpace Omega P, f w ∂P.completion) = ∫ w, f w ∂P := by
  classical
  let hle : m ≤ (inferInstance : MeasurableSpace (NullMeasurableSpace Omega P)) :=
    fun _ hs => hs.nullMeasurableSet
  have htrim : P.completion.trim hle = P := by
    apply @Measure.ext Omega m
    intro B hB
    exact (trim_measurableSet_eq (μ := P.completion) hle hB).trans rfl
  by_cases h : AEStronglyMeasurable f P
  · have h' : AEStronglyMeasurable f (P.completion.trim hle) :=
      (congrArg (fun Q : @Measure Omega m => AEStronglyMeasurable f Q) htrim).mpr h
    exact (integral_trim_ae hle h').trans (congrArg (fun Q : Measure Omega => ∫ w, f w ∂Q) htrim)
  · have hc : ¬ AEStronglyMeasurable (fun w : NullMeasurableSpace Omega P => f w) P.completion := by
      intro he
      have hm : Measurable (fun w : NullMeasurableSpace Omega P => f w) := by
        exact he.stronglyMeasurable_mk.measurable.congr_ae he.ae_eq_mk.symm
      have hn : NullMeasurable f P := fun B hB => hm hB
      exact h hn.aemeasurable.aestronglyMeasurable
    rw [integral_undef (fun hw => hc hw.aestronglyMeasurable),
      integral_undef (fun hw => h hw.aestronglyMeasurable)]


private theorem realLevyNonAntitoneReachesEveryPositiveLevelV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
    (hNot : ¬ ∀ᵐ w ∂P, Antitone (fun t => X t w))
    (x : ℝ) : ∃ t : NNReal, 0 < t ∧ 0 < P {w | x < X t w} := by
  classical
  let Y (t : NNReal) (w : Ω) := if t = 0 then 0 else X t w
  have hYm (t : NNReal) : Measurable (Y t) := by
    by_cases ht : t = 0
    · simp [Y,ht]
    · simpa [Y,ht] using hX.1 t
  obtain ⟨F,hNat⟩ := Kyprianou.Ch03.completedNaturalFiltrationExistsV1 P Y hYm
  have hI := completedNaturalFiltrationFutureRectanglesV1 P F X hX hNat
  have hSome : ∃ t : NNReal, 0 < P {w | 0 < X t w} := by
    by_contra! he
    exact hNot (Kyprianou.Ch06.WorkerC.nonpositiveLevyAntitone P (fun t => F t) X hX hI
      (fun t => le_antisymm (he t) bot_le))
  obtain ⟨t,ht⟩ := hSome
  have ht0 : 0 < t := by
    by_contra! hn
    have ht' : t = 0 := le_antisymm hn bot_le
    subst t
    have he : P {w | 0 < X 0 w} = 0 := by
      rw [← measure_empty (μ := P)]
      apply measure_congr
      filter_upwards [hX.2.1] with w h0
      apply propext
      change 0 < X 0 w ↔ False
      simp [h0]
    exact (lt_irrefl _ (he ▸ ht))
  have hAt (s : NNReal) (hs : s ≠ 0) : Measurable[F s] (X s) := by
    simpa only [Y,hs,↓reduceIte] using
      Kyprianou.Ch03.completedNaturalCoordinateAdaptedV1 P Y F hNat s
  let d (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have hMargin : ∃ n : ℕ, 0 < P {w | d n < X t w} := by
    by_contra! hh
    have hsub : {w | 0 < X t w} ⊆ ⋃ n : ℕ, {w | d n < X t w} := by
      intro w hw
      change 0 < X t w at hw
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt hw
      exact mem_iUnion.mpr ⟨n,hn⟩
    have hz : P (⋃ n : ℕ, {w | d n < X t w}) = 0 := by
      apply measure_iUnion_null
      intro n
      exact le_antisymm (hh n) bot_le
    exact (not_le_of_gt ht) ((measure_mono hsub).trans (le_of_eq hz))
  obtain ⟨k,hk⟩ := hMargin
  let e := d k
  have he : 0 < e := hd k
  have hN (n : ℕ) : 0 < P {w | ((n:ℝ)+1) * e < X (((n:NNReal)+1)*t) w} := by
    induction n with
    | zero => simpa [e] using hk
    | succ n hn =>
      let s : NNReal := ((n:NNReal)+1)*t
      have hs0 : 0 < s := mul_pos (by positivity : 0 < (n:NNReal)+1) ht0
      let A : Fin 1 → Set ℝ := fun _ => Ioi e
      let B : Set Ω := {w | ((n:ℝ)+1)*e < X s w}
      have hBm : MeasurableSet[F s] B := measurableSet_lt measurable_const (hAt s hs0.ne')
      have hRect := hI s 1 (fun _ => t) A B (fun _ => measurableSet_Ioi) hBm
      have hRect' : P {w | w ∈ B ∧ e < X (s+t) w - X s w} =
          P B * P {w | e < X t w} := by
        simpa only [A,Fin.forall_fin_one,mem_Ioi] using hRect
      have hs : s+t = (((n+1:ℕ):NNReal)+1)*t := by
        simp only [s,Nat.cast_add,Nat.cast_one]; ring
      have hsub : {w | w ∈ B ∧ e < X (s+t) w - X s w} ⊆
          {w | ((((n+1:ℕ):ℝ)+1) * e < X ((((n+1:ℕ):NNReal)+1)*t) w)} := by
        intro w hw
        have h1 : ((n:ℝ)+1)*e < X s w := hw.1
        have h2 := hw.2
        rw [hs] at h2
        change ((((n+1:ℕ):ℝ)+1) * e < X ((((n+1:ℕ):NNReal)+1)*t) w)
        push_cast at h2 ⊢
        linarith
      apply lt_of_lt_of_le _ (measure_mono hsub)
      rw [hRect']
      exact bot_lt_iff_ne_bot.mpr (mul_ne_zero hn.ne' hk.ne')
  obtain ⟨n,hn⟩ := exists_nat_gt (x / e)
  have hn' : x < ((n:ℝ)+1)*e :=
    (div_lt_iff₀ he).mp (hn.trans (lt_add_one _))
  refine ⟨((n:NNReal)+1)*t,mul_pos (by positivity) ht0,?_⟩
  exact (hN n).trans_le (measure_mono (fun w hw => hn'.trans hw))

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (Psi : Real → Complex)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hPsi : ∀ (t : NNReal) (theta : Real),
      (∫ omega, Complex.exp
        (Complex.I * (↑(theta * X t omega) : Complex)) ∂P) =
      Complex.exp (-(↑(t : Real) : Complex) * Psi theta)) :
    let upCreeps : Prop :=
      0 < Kyprianou.Ch05.creepingProbability
        P X (fun _ => (⊤ : WithTop NNReal)) 1
    let downCreeps : Prop :=
      0 < Kyprianou.Ch05.creepingProbability
        P (fun t omega => -X t omega)
          (fun _ => (⊤ : WithTop NNReal)) 1
    let finiteVariationJumpMass : Prop :=
      (∫⁻ x : Real in {x | |x| < 1},
        ENNReal.ofReal |x| ∂Pi) < ⊤
    let canonicalDrift : Real :=
      b - ∫ x : Real in {x | |x| < 1}, x ∂Pi
    (sigma2 = 0 → Pi (Set.Ioi 0) = 0 →
       (¬ ∀ᵐ omega ∂P,
         Monotone (fun t : NNReal => -X t omega)) →
       ¬ downCreeps) := by
  dsimp only
  intro hσ hSpectral hNot
  classical
  let Q := P.completion
  let Ωc := NullMeasurableSpace Omega P
  letI : IsProbabilityMeasure Q := ⟨measure_univ (μ := P)⟩
  let pi : Ωc → Omega := fun w => w
  have hpi : Measurable pi := fun B hB => hB.nullMeasurableSet
  have hmap : Measure.map pi Q = P := by
    ext A hA
    rw [Measure.map_apply hpi hA]
    rfl
  let Xc : NNReal → Ωc → ℝ := fun t w => X t w
  have hXc : IsRealLevyProcess Q Xc :=
    realLevyProcessPullsBackAlongMeasurePreservingV1 P Q pi ⟨hpi,hmap⟩ X hX
  have hTc : IsLevyKhintchineTriplet Q Xc b sigma2 Pi := by
    refine ⟨hTriplet.1,hTriplet.2.1,hTriplet.2.2.1,?_⟩
    intro t θ
    exact (bochnerIntegralPreservedByCompletionV1 P
      (fun w => Complex.exp (Complex.I*((θ*X t w:ℝ):ℂ)))).trans (hTriplet.2.2.2 t θ)
  have hIci : Pi (Ici (0:ℝ)) = 0 := by
    have he : Ici (0:ℝ) = {0} ∪ Ioi 0 := by ext t; simp [le_iff_eq_or_lt,eq_comm]
    rw [he]
    exact measure_union_null hTriplet.1 hSpectral
  obtain ⟨F,L,hSame,_,_,_⟩ := Kyprianou.Ch06.Bridges.spectrallyNegativeSourceToAvram
    Q Xc b sigma2 Pi hXc hTc hIci
  have hNA : ¬ ∀ᵐ w ∂Q, Antitone (fun t => Xc t w) := by
    intro h
    apply hNot
    have hp : ∀ᵐ w ∂P, Antitone (fun t => X t w) := h
    filter_upwards [hp] with w hw
    intro a b hab
    exact neg_le_neg (hw hab)
  obtain ⟨t,ht,hPos⟩ := realLevyNonAntitoneReachesEveryPositiveLevelV1 Q Xc hXc hNA 1
  let T (w : Ωc) := Kyprianou.Ch03.firstHittingTime L.X (Ioi (1:ℝ)) w
  have hFin (w : Ωc) (hw : T w != ⊤) : T w = (↑((T w).untopD (0:NNReal)) : WithTop NNReal) := by
    have hnt : T w ≠ ⊤ := by simpa using hw
    obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp hnt
    rw [← hr,WithTop.untopD_coe]
  have hC := Kyprianou.Ch03.firstPassage_creepingOnFiniteHit Q F L 1 zero_le_one
    (fun w => (T w).untopD 0) hFin
  have hUPc : 0 < creepingProbability Q Xc (fun _ => ⊤) 1 := by
    have hAE : {w | PassageFinite Xc (fun _ => ⊤) 1 w ∧
        passageOvershoot Xc (fun _ => ⊤) 1 w = 0} =ᵐ[Q]
          {w | strictUpcrossing Xc (fun _ => ⊤) 1 w ≠ ⊤} := by
      filter_upwards [hSame,hC] with w hw hc
      apply propext
      change (strictUpcrossing Xc (fun _ => ⊤) 1 w ≠ ⊤ ∧
        Xc ((strictUpcrossing Xc (fun _ => ⊤) 1 w).untopD 0) w - 1 = 0) ↔
          strictUpcrossing Xc (fun _ => ⊤) 1 w ≠ ⊤
      have hEq : strictUpcrossing Xc (fun _ => ⊤) 1 w = T w := by
        unfold T
        rw [← Kyprianou.Ch05.unkilledStrictUpcrossing_eq_firstHittingTime L.X
          (fun _ => ⊤) (fun _ => rfl) 1 w]
        unfold strictUpcrossing
        simp only [hw]
      rw [hEq]
      exact ⟨And.left, fun hn => ⟨hn, by rw [← hw, hc hn,sub_self]⟩⟩
    unfold creepingProbability
    rw [measure_congr hAE]
    apply ENNReal.toReal_pos _ (measure_ne_top Q _)
    apply ne_of_gt
    apply hPos.trans_le
    apply measure_mono
    intro w hw
    change strictUpcrossing Xc (fun _ => ⊤) 1 w ≠ ⊤
    have hle : strictUpcrossing Xc (fun _ => ⊤) 1 w ≤ (t:WithTop NNReal) := by
      unfold strictUpcrossing
      exact sInf_le ⟨t,⟨ht,WithTop.coe_lt_top _,hw⟩,rfl⟩
    exact ne_of_lt (hle.trans_lt (WithTop.coe_lt_top t))
  have hUP : 0 < creepingProbability P X (fun _ => ⊤) 1 := hUPc
  have hTwo := (Kyprianou.Ch07.exercise7_6_GaussianAndTwoSidedCreeping
    P X b sigma2 Pi Psi hX hTriplet hPsi).2
  intro hDown
  have hPositive := hTwo.mp ⟨hUP,hDown⟩
  rw [hσ] at hPositive
  exact (lt_irrefl _ hPositive)

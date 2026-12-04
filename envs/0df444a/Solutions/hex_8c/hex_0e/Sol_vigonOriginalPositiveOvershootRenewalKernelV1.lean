-- Prove2me | solution 1 for vigonOriginalPositiveOvershootRenewalKernelV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:38:16.300338+00:00
-- url     : https://prove2.me/submissions/b585fbbb-ef43-41fb-b135-aa1bb43dc1b4

import Theorems.hex_fa.hex_ad.Thm_actualBivariateLadderKernelMeasurableV1
import Mathlib.MeasureTheory.Measure.GiryMonad
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_a3.hex_9a.Thm_realLevyTripletAndLeftVersionPreservedByCompletionV1
import Theorems.hex_47.hex_6c.Thm_tendsto_leftLimWithin_of_tendsto
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Theorems.hex_0a.hex_77.Thm_strictUpcrossingPositiveOvershootSelectsUniqueTimeV1
import Definitions.hex_f5.hex_06.Def_Kyprianou_Ch07_QuintuplePrePassageObservables
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Theorems.hex_ae.hex_a4.Thm_Kyprianou_Ch07_quintupleFirstPassageLaw
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem actualBivariateLadderPotentialExistsOnCompleteSampleV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLm : ∀ t, Measurable (L t))
    (hMono : ∀ᵐ w ∂P, Monotone (fun r => L r w)) :
    ∃ U : Measure (NNReal × ℝ), ∀ B : Set (NNReal × ℝ), MeasurableSet B →
      U B = ∫⁻ s : ℝ in Ici 0, P {w | let t := inverseLocalTime L s.toNNReal w
        t ≠ ⊤ ∧ ((t.untopD 0),runningMaximum X (t.untopD 0) w) ∈ B} ∂volume := by
  obtain ⟨I,H,K,hmI,hmH,hmK,hVersion,hDef,hLaw⟩ :=
    actualBivariateLadderKernelMeasurableV1 P X L hX hLm hMono
  let f : ℝ × ℝ → NNReal × ℝ := fun z => (z.1.toNNReal,z.2)
  have hf : Measurable f := (continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd
  let μ := ((volume : Measure ℝ).restrict (Ici 0)).bind K
  refine ⟨μ.map f,?_⟩
  intro B hB
  rw [Measure.map_apply hf hB, Measure.bind_apply (hB.preimage hf) hmK.aemeasurable]
  apply lintegral_congr
  intro t
  rw [hLaw t _ (hB.preimage hf)]
  simp [f,preimage]

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem canonicalLeftVersionAndPrefixBoundsOfRealLevyV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X) :
    Kyprianou.Ch05.IsLeftLimitVersion P X (fun t w => Function.leftLim (fun r => X r w) t) ∧
      (∀ᵐ w ∂P, X 0 w = 0 ∧
        (∀ t : NNReal, 0 < t → Tendsto (fun s => X s w) (𝓝[<] t)
          (𝓝 (Function.leftLim (fun s => X s w) t))) ∧
        ∀ t, BddAbove {h : ℝ | ∃ r : NNReal, r < t ∧ h = X r w}) := by
  have hL : Kyprianou.Ch05.IsLeftLimitVersion P X (fun t w => Function.leftLim (fun r => X r w) t) := by
    filter_upwards [hX.2.2.2.2] with w hw
    intro t ht
    have hEx := (hw t).2.resolve_left (ne_of_gt ht)
    have hh := tendsto_leftLimWithin_of_tendsto (s := (univ : Set NNReal))
      (f := fun r => X r w) (a := t) (by simpa using hEx)
    unfold Function.leftLimWithin at hh
    rwa [show Iio t ∩ (univ : Set NNReal) = Iio t from inter_univ _] at hh
  refine ⟨hL,?_⟩
  filter_upwards [hL, hX.2.1, hX.2.2.2.2] with w hwL hzero hw
  refine ⟨hzero,hwL,?_⟩
  intro t
  have hLin (s : NNReal) : ∃ r : ℝ, Tendsto (fun u => X u w) (𝓝[Iio s] s) (𝓝 r) := by
    rcases (hw s).2 with (rfl | hs)
    · exact ⟨0,by simp⟩
    · exact hs
  obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
    (fun u => X u w) (fun s => (hw s).1.tendsto) hLin t
  exact ⟨b,by rintro _ ⟨r,hr,rfl⟩; exact hb ⟨⟨r,⟨zero_le,hr.le⟩⟩,rfl⟩⟩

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

private theorem actualAdmissibleBivariateLadderPotentialExistsV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (F : NNReal → MeasurableSpace Ω) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L) :
    ∃ U : Measure (NNReal × ℝ), ∀ B : Set (NNReal × ℝ), MeasurableSet B →
      U B = ∫⁻ s : ℝ in Ici 0, P {w | let t := inverseLocalTime L s.toNNReal w
        t ≠ ⊤ ∧ ((t.untopD 0),runningMaximum X (t.untopD 0) w) ∈ B} ∂volume := by
  let X' (t : NNReal) (w : NullMeasurableSpace Ω P) := X t w
  let L' (t : NNReal) (w : NullMeasurableSpace Ω P) := L t w
  let Q := P.completion
  letI : IsProbabilityMeasure Q := ⟨by rw [show Q univ = P univ from P.completion_apply univ]; exact measure_univ⟩
  letI : Q.IsComplete := Measure.completion.isComplete P
  let p : NullMeasurableSpace Ω P → Ω := fun w => w
  have hp : Measurable p := fun B hB => hB.nullMeasurableSet
  have hmp : Measure.map p Q = P := by
    ext B hB
    rw [Measure.map_apply hp hB]
    exact P.completion_apply B
  have hX' : IsRealLevyProcess Q X' := realLevyProcessPullsBackAlongMeasurePreservingV1 P Q p ⟨hp,hmp⟩ X hX
  have hM (t : NNReal) : Measurable (L' t) := by
    have hh : Measurable (L t) := (hLocal.2.2.1 t).mono (hLocal.1.2 t) le_rfl
    intro A hA
    exact (hh hA).nullMeasurableSet
  have hMon : ∀ᵐ w ∂Q, Monotone (fun t => L' t w) := by
    apply ae_iff.mpr
    rw [show Q {w : NullMeasurableSpace Ω P | ¬ Monotone (fun t => L' t w)} =
      P {w : Ω | ¬ Monotone (fun t => L t w)} from P.completion_apply _]
    exact ae_iff.mp (hLocal.2.2.2.1.mono (fun w h => h.2.1))
  obtain ⟨U,hU⟩ := actualBivariateLadderPotentialExistsOnCompleteSampleV1 Q X' L' hX' hM hMon
  refine ⟨U,?_⟩
  intro B hB
  rw [hU B hB]
  apply lintegral_congr
  intro s
  exact P.completion_apply _

open MeasureTheory Set Filter Kyprianou.Ch07
open scoped ENNReal NNReal Topology
set_option autoImplicit false

private theorem quintuplePositiveOvershootRectangleMarginalEventV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X L : NNReal → Ω → ℝ) (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hPath : ∀ᵐ w ∂P, X 0 w = 0 ∧
      (∀ t : NNReal, 0 < t → Tendsto (fun s => X s w) (𝓝[<] t) (𝓝 (L t w))) ∧
      ∀ t : NNReal, BddAbove {h : ℝ | ∃ r : NNReal, r < t ∧ h = X r w}) :
    let death : Ω → WithTop NNReal := fun _ => ⊤
    P {w | let t := Kyprianou.Ch05.passageFiniteTime X death x w
      Kyprianou.Ch05.PassageFinite X death x w ∧ y < X t w - x} =
    P {w | let t := Kyprianou.Ch05.passageFiniteTime X death x w
      let g := lastMaximumContactBeforeUpcrossing X x w
      let h := maximumBeforeUpcrossing X x w
      Kyprianou.Ch05.PassageFinite X death x w ∧
      t-g ∈ (univ : Set NNReal) ∧ g ∈ (univ : Set NNReal) ∧
      X t w-x ∈ Ioi y ∧ x-L t w ∈ Ici (0 : ℝ) ∧ x-h ∈ Icc (0 : ℝ) x} := by
  let death : Ω → WithTop NNReal := fun _ => ⊤
  apply measure_congr
  filter_upwards [hPath] with w hw
  obtain ⟨h0,hL,hb⟩ := hw
  let t := Kyprianou.Ch05.passageFiniteTime X death x w
  let h := sSup {h : ℝ | ∃ r : NNReal, r < t ∧ h = X r w}
  change (Kyprianou.Ch05.PassageFinite X death x w ∧ y < X t w-x) =
    (Kyprianou.Ch05.PassageFinite X death x w ∧
      t-lastMaximumContactBeforeUpcrossing X x w ∈ (univ : Set NNReal) ∧
      lastMaximumContactBeforeUpcrossing X x w ∈ (univ : Set NNReal) ∧
      X t w-x ∈ Ioi y ∧ x-L t w ∈ Ici (0 : ℝ) ∧ x-h ∈ Icc (0 : ℝ) x)
  apply propext
  constructor
  · rintro ⟨hFin,hOver⟩
    have hXp : x < X t w := sub_pos.mp (hy.trans hOver)
    have hX0 : X 0 w ≤ x := by rw [h0]; exact hx.le
    obtain ⟨ht,_,hPre⟩ := (strictUpcrossingPositiveOvershootSelectsUniqueTimeV1 X w x hX0 t).1
      ⟨hFin,rfl,hXp⟩
    have hz : 0 ≤ h := by
      have h0le := le_csSup (hb t) (show X 0 w ∈ {h : ℝ | ∃ r : NNReal, r < t ∧ h = X r w}
        from ⟨0,ht,rfl⟩)
      simpa [h0] using h0le
    have hhx : h ≤ x := csSup_le ⟨X 0 w,0,ht,rfl⟩ (by rintro _ ⟨r,hr,rfl⟩; exact hPre r hr)
    have hTL : Tendsto Real.toNNReal (𝓝[<] (t : ℝ)) (𝓝[<] t) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,?_⟩
      · simpa using (continuous_real_toNNReal.tendsto (t:ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu
        by_cases hu0 : 0 ≤ u
        · exact (Real.toNNReal_lt_iff_lt_coe hu0).2 hu
        · rw [Real.toNNReal_of_nonpos (le_of_not_ge hu0)]
          exact ht
    letI : (𝓝[<] (t:ℝ)).NeBot := nhdsWithin_Iio_neBot le_rfl
    letI : (𝓝[<] t).NeBot := hTL.neBot
    have hLx : L t w ≤ x := le_of_tendsto (hL t ht) (by filter_upwards [self_mem_nhdsWithin (s := Iio t)] with r hr; exact hPre r hr)
    exact ⟨hFin,trivial,trivial,hOver,sub_nonneg.mpr hLx,⟨sub_nonneg.mpr hhx,by linarith⟩⟩
  · rintro ⟨hFin,_,_,hOver,_,_⟩
    exact ⟨hFin,hOver⟩

open MeasureTheory Set
open scoped ENNReal NNReal
set_option autoImplicit false

private theorem heightMarginalRestrictedIntegralV1
    (U : Measure (NNReal × ℝ)) (B : Set ℝ) (hB : MeasurableSet B)
    (f : ℝ → ENNReal) (hf : Measurable f) :
    (∫⁻ z in Prod.snd ⁻¹' B, f z.2 ∂U) = ∫⁻ h in B, f h ∂(U.map Prod.snd) := by
  rw [← lintegral_indicator (hB.preimage measurable_snd), ← lintegral_indicator hB,
    lintegral_map (hf.indicator hB) measurable_snd]
  apply lintegral_congr
  intro z
  by_cases hz : z.2 ∈ B <;> simp [hz]

private theorem quintuplePositiveOvershootRectangleMarginalKernelV1
    (Pi : Measure ℝ) (U Uhat : Measure (NNReal × ℝ))
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (∫⁻ sh : NNReal × ℝ in
        {sh | sh.1 ∈ (univ : Set NNReal) ∧ 0 ≤ sh.2 ∧ sh.2 ≤ x},
        (∫⁻ tz : NNReal × ℝ in {tz | tz.1 ∈ (univ : Set NNReal) ∧ 0 ≤ tz.2},
          (if (x-sh.2) ∈ Icc (0 : ℝ) x ∧ (x-sh.2+tz.2) ∈ Ici (0 : ℝ)
           then Pi {z : ℝ | 0 < z-(x-sh.2+tz.2) ∧ z-(x-sh.2+tz.2) ∈ Ioi y}
           else 0) ∂Uhat) ∂U) =
      ∫⁻ h in Icc 0 x, ∫⁻ z in Ici 0, Pi (Ioi (y+x-h+z)) ∂(Uhat.map Prod.snd) ∂(U.map Prod.snd) := by
  classical
  let A : Set (NNReal × ℝ) := Prod.snd ⁻¹' Icc (0 : ℝ) x
  let B : Set (NNReal × ℝ) := Prod.snd ⁻¹' Ici (0 : ℝ)
  have hA : MeasurableSet A := measurableSet_Icc.preimage measurable_snd
  have hB : MeasurableSet B := measurableSet_Ici.preimage measurable_snd
  have heA : {sh : NNReal × ℝ | sh.1 ∈ (univ : Set NNReal) ∧ 0 ≤ sh.2 ∧ sh.2 ≤ x} = A := by
    ext sh
    simp [A]
  have heB : {tz : NNReal × ℝ | tz.1 ∈ (univ : Set NNReal) ∧ 0 ≤ tz.2} = B := by
    ext tz
    simp [B]
  rw [heA, heB]
  let f (h : ℝ) := ∫⁻ z in Ici 0, Pi (Ioi (y+x-h+z)) ∂(Uhat.map Prod.snd)
  have hf : Monotone f := by
    intro a b hab
    apply lintegral_mono
    intro z
    exact measure_mono (Ioi_subset_Ioi (by linarith))
  rw [← heightMarginalRestrictedIntegralV1 U (Icc (0 : ℝ) x) measurableSet_Icc f hf.measurable]
  apply setLIntegral_congr_fun hA
  intro sh hs
  have hs' : sh.2 ∈ Icc (0 : ℝ) x := hs
  have hInner : Antitone (fun z : ℝ => Pi (Ioi (y+x-sh.2+z))) := by
    intro a b hab
    exact measure_mono (Ioi_subset_Ioi (by linarith))
  change _ = f sh.2
  unfold f
  rw [← heightMarginalRestrictedIntegralV1 Uhat (Ici (0 : ℝ)) measurableSet_Ici _ hInner.measurable]
  apply setLIntegral_congr_fun hB
  intro tz ht
  have ht' : 0 ≤ tz.2 := ht
  have hCond : (x-sh.2) ∈ Icc (0 : ℝ) x ∧ (x-sh.2+tz.2) ∈ Ici (0 : ℝ) := by
    change (0 ≤ x-sh.2 ∧ x-sh.2 ≤ x) ∧ 0 ≤ x-sh.2+tz.2
    exact ⟨⟨by linarith [hs'.2],by linarith [hs'.1]⟩,by linarith [hs'.2]⟩
  have he : {z : ℝ | 0 < z-(x-sh.2+tz.2) ∧ z-(x-sh.2+tz.2) ∈ Ioi y} =
      Ioi (y+x-sh.2+tz.2) := by
    ext q
    change (0 < q-(x-sh.2+tz.2) ∧ y < q-(x-sh.2+tz.2)) ↔ y+x-sh.2+tz.2 < q
    constructor
    · intro h; linarith [h.2]
    · intro h; constructor <;> linarith
  simp only [hCond, he, true_and, if_true]

open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch07 Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Lup Ldown : NNReal → Omega → NNReal)
    (b : Real) (sigma2 : NNReal)
    (Pi Uhat : Measure Real)
    (Psi : Real → Complex)
    (kappaUp kappaDown : Complex → Complex)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hXTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet
      P X b sigma2 Pi)
    (hLocalUp : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum
      P F X Lup)
    (hLocalDown : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum
      P F (fun t omega => -X t omega) Ldown)
    (hPsi : ∀ (t : NNReal) (theta : Real),
      (∫ omega, Complex.exp
        (Complex.I * (↑(theta * X t omega) : Complex)) ∂P) =
      Complex.exp (-(↑(t : Real) : Complex) * Psi theta))
    (hUpCharacteristic : ∀ (t : NNReal) (theta : Real),
      (∫ omega,
        let tau := Kyprianou.Ch06.inverseLocalTime Lup t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp
          (Complex.I * (theta : Complex) *
            (↑(Kyprianou.Ch06.runningMaximum X
              (tau.untopD 0) omega) : Complex)) ∂P) =
        Complex.exp (-((t : Real) : Complex) *
          kappaUp (-(Complex.I * (theta : Complex)))))
    (hDownCharacteristic : ∀ (t : NNReal) (theta : Real),
      (∫ omega,
        let tau := Kyprianou.Ch06.inverseLocalTime Ldown t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp
          (-(Complex.I * (theta : Complex)) *
            (↑(Kyprianou.Ch06.runningMaximum
              (fun s w => -X s w) (tau.untopD 0) omega) : Complex)) ∂P) =
        Complex.exp (-((t : Real) : Complex) *
          kappaDown (Complex.I * (theta : Complex))))
    (hWienerHopfNormalization : ∀ theta : Real,
      kappaUp (-(Complex.I * (theta : Complex))) *
        kappaDown (Complex.I * (theta : Complex)) = Psi theta)
    (hDescendingPotential : ∀ B : Set Real, MeasurableSet B →
      Uhat B =
        ∫⁻ t : Real in Set.Ici 0,
          P {omega | let tau :=
              Kyprianou.Ch06.inverseLocalTime Ldown (Real.toNNReal t) omega
            tau ≠ ⊤ ∧
              Kyprianou.Ch06.runningMaximum
                (fun s w => -X s w) (tau.untopD 0) omega ∈ B}
          ∂volume) :

    ∃ U : Measure ℝ,
      (∀ B : Set ℝ, MeasurableSet B → U B = ∫⁻ r : ℝ in Ici 0,
        P {w | let t := inverseLocalTime Lup r.toNNReal w
          t ≠ ⊤ ∧ runningMaximum X (t.untopD 0) w ∈ B} ∂volume) ∧
      ∀ x y : ℝ, 0 < x → 0 < y →
        (let death : Omega → WithTop NNReal := fun _ => ⊤
         P {w | let t := Kyprianou.Ch05.passageFiniteTime X death x w
           Kyprianou.Ch05.PassageFinite X death x w ∧ y < X t w - x}) =
        ∫⁻ h in Icc 0 x, ∫⁻ z in Ici 0, Pi (Ioi (y+x-h+z)) ∂Uhat ∂U := by
  let Xleft (t : NNReal) (w : Omega) := Function.leftLim (fun r => X r w) t
  obtain ⟨hLeft,hGeometry⟩ := canonicalLeftVersionAndPrefixBoundsOfRealLevyV1 P X hX
  obtain ⟨U,hU⟩ := actualAdmissibleBivariateLadderPotentialExistsV1 P X F Lup hX hLocalUp
  have hNeg : Kyprianou.Ch06.IsRealLevyProcess P (fun t w => -X t w) :=
    Kyprianou.Ch07.realLevyProcessNegation P X hX
  obtain ⟨V,hV⟩ := actualAdmissibleBivariateLadderPotentialExistsV1 P (fun t w => -X t w) F Ldown hNeg hLocalDown
  have hVhat : V.map Prod.snd = Uhat := by
    ext B hB
    rw [Measure.map_apply measurable_snd hB, hV _ (hB.preimage measurable_snd), hDescendingPotential B hB]
    rfl
  refine ⟨U.map Prod.snd,?_,?_⟩
  · intro B hB
    rw [Measure.map_apply measurable_snd hB, hU _ (hB.preimage measurable_snd)]
    rfl
  · intro x y hx hy
    have hQ := Kyprianou.Ch07.quintupleFirstPassageLaw
      P X Xleft F Lup Ldown b sigma2 Pi U V Psi kappaUp kappaDown hX hNonCompound
      hXTriplet hLeft hLocalUp hLocalDown hU hV hPsi hUpCharacteristic hDownCharacteristic
      hWienerHopfNormalization x hx univ univ (Ioi y) (Ici 0) (Icc 0 x)
      MeasurableSet.univ MeasurableSet.univ measurableSet_Ioi measurableSet_Ici measurableSet_Icc
      (fun _ h => hy.trans h) (fun _ h => h) (fun _ h => h)
    have he := quintuplePositiveOvershootRectangleMarginalEventV1 P X Xleft x y hx hy hGeometry
    have hk := quintuplePositiveOvershootRectangleMarginalKernelV1 Pi U V x y hx hy
    rw [hVhat] at hk
    refine he.trans (hQ.trans (Eq.trans ?_ hk))
    apply lintegral_congr
    intro sh
    apply lintegral_congr
    intro tz
    by_cases h : (x-sh.2) ∈ Icc (0 : ℝ) x ∧ (x-sh.2+tz.2) ∈ Ici (0 : ℝ) <;> simp [h]

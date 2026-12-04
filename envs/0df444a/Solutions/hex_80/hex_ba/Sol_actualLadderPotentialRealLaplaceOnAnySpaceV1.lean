-- Prove2me | solution 1 for actualLadderPotentialRealLaplaceOnAnySpaceV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T14:53:54.212256+00:00
-- url     : https://prove2.me/submissions/33e4e31a-6c5a-4cdc-98ca-651ba8ed013f

import Mathlib
import Theorems.hex_f5.hex_55.Thm_Kyprianou_Ch06_WorkerC_measurableInverseJoint
import Theorems.hex_8c.hex_4d.Thm_Kyprianou_Ch06_WorkerC_runningMaximumAdaptedRightContinuous
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_00.hex_a4.Thm_complexExponentialSemigroupParameterUniqueV1
import Theorems.hex_64.hex_e1.Thm_integratedKilledSemigroupTestLaplaceV1
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem actualBivariateLadderKernelMeasurableV1
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X) (hLm : ∀ t, Measurable (L t))
    (hMono : ∀ᵐ w ∂P, Monotone (fun r => L r w)) :
    ∃ (I : ℝ × Omega → WithTop NNReal) (H : ℝ × Omega → ℝ × ℝ)
      (K : ℝ → Measure (ℝ × ℝ)),
      Measurable I ∧ Measurable H ∧ Measurable K ∧
      (∀ᵐ w ∂P, ∀ r : ℝ,
        I (r,w) = inverseLocalTime L r.toNNReal w ∧
        H (r,w) =
          ((((inverseLocalTime L r.toNNReal w).untopD 0 : NNReal) : ℝ),
            runningMaximum X ((inverseLocalTime L r.toNNReal w).untopD 0) w)) ∧
      (∀ r, K r = Measure.map (fun w => H (r,w))
        (P.restrict {w | I (r,w) ≠ ⊤})) ∧
      ∀ (r : ℝ) (B : Set (ℝ × ℝ)), MeasurableSet B →
      K r B = P {w | let t := inverseLocalTime L r.toNNReal w
        t ≠ ⊤ ∧ (((t.untopD 0 : NNReal) : ℝ),runningMaximum X (t.untopD 0) w) ∈ B} := by
  classical
  obtain ⟨J,hJ,hJval⟩ := Kyprianou.Ch06.WorkerC.measurableInverseJoint L hLm
  obtain ⟨hM,hMrc⟩ := Kyprianou.Ch06.WorkerC.runningMaximumAdaptedRightContinuous P
    (fun _ => m) X hX ⟨fun _ _ _ => le_rfl,fun _ => le_rfl⟩
    (fun _ _ h => measurableSet_of_null h) hX.1
  obtain ⟨E,hE,hEval⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
  let I (z : ℝ × Omega) := J (z.1.toNNReal,z.2)
  let V (z : ℝ × Omega) := (I z).untopD 0
  let H (z : ℝ × Omega) : ℝ × ℝ := ((V z : ℝ),E ((fun u => runningMaximum X u z.2),V z))
  have hI : Measurable I := hJ.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have hV : Measurable V := (WithTop.measurable_untopD 0).comp hI
  have hMax : Measurable (fun w t => runningMaximum X t w) := measurable_pi_lambda _ hM
  have hH : Measurable H :=
    (NNReal.continuous_coe.measurable.comp hV).prodMk
      (hE.comp ((hMax.comp measurable_snd).prodMk hV))
  let K (r : ℝ) := Measure.map (fun w => H (r,w)) (P.restrict {w | I (r,w) ≠ ⊤})
  have hIeq : ∀ᵐ w ∂P, ∀ r : ℝ, I (r,w) = inverseLocalTime L r.toNNReal w :=
    hMono.mono (fun w hw r => hJval w hw r.toNNReal)
  have hAE : ∀ᵐ w ∂P, ∀ r : ℝ, I (r,w) = inverseLocalTime L r.toNNReal w ∧
      H (r,w) = ((((inverseLocalTime L r.toNNReal w).untopD 0 : NNReal) : ℝ),
        runningMaximum X ((inverseLocalTime L r.toNNReal w).untopD 0) w) := by
    filter_upwards [hIeq,hMrc] with w hw hrc r
    exact ⟨hw r,by simp only [H,V,hw r,hEval _ hrc]⟩
  have hS : MeasurableSet {z : ℝ × Omega | I z ≠ ⊤} := (hI (measurableSet_singleton ⊤)).compl
  have hKB (r : ℝ) (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) :
      K r B = P {w | I (r,w) ≠ ⊤ ∧ H (r,w) ∈ B} := by
    have hp : Measurable (fun w : Omega => (r,w)) := measurable_const.prodMk measurable_id
    have hHr : Measurable (fun w : Omega => H (r,w)) := hH.comp hp
    rw [show K r = Measure.map (fun w => H (r,w)) (P.restrict {w | I (r,w) ≠ ⊤}) from rfl,
      Measure.map_apply hHr hB,
      Measure.restrict_apply (hHr hB)]
    congr 1
    ext w
    exact and_comm
  have hKm : Measurable K := by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    let E' : Set (ℝ × Omega) := {z | I z ≠ ⊤ ∧ H z ∈ B}
    have hEm : MeasurableSet E' := hS.inter (hH hB)
    let f : ℝ × Omega → ENNReal := E'.indicator (fun _ => 1)
    have hf : Measurable f := measurable_const.indicator hEm
    have hp (r : ℝ) : Measurable (fun w : Omega => (r,w)) := measurable_const.prodMk measurable_id
    have heq : (fun r => K r B) = fun r => ∫⁻ w, f (r,w) ∂P := by
      funext r
      rw [hKB r B hB]
      have he : (fun w => f (r,w)) = ({w | I (r,w) ≠ ⊤ ∧ H (r,w) ∈ B} : Set Omega).indicator (fun _ => 1) := by
        funext w
        rfl
      have hEr : MeasurableSet {w | I (r,w) ≠ ⊤ ∧ H (r,w) ∈ B} := (hp r) hEm
      rw [he]
      exact (lintegral_indicator_one (μ := P) hEr).symm
    rw [heq]
    apply Measurable.lintegral_prod_right
    change Measurable f
    exact hf
  refine ⟨I,H,K,hI,hH,hKm,hAE,fun _ => rfl,?_⟩
  intro r B hB
  rw [hKB r B hB]
  apply measure_congr
  filter_upwards [hAE] with w hw
  obtain ⟨hIr,hHr⟩ := hw r
  change (I (r,w) ≠ ⊤ ∧ H (r,w) ∈ B) =
    (inverseLocalTime L r.toNNReal w ≠ ⊤ ∧
      ((((inverseLocalTime L r.toNNReal w).untopD 0 : NNReal) : ℝ),
        runningMaximum X ((inverseLocalTime L r.toNNReal w).untopD 0) w) ∈ B)
  rw [hIr,hHr]


private theorem subprobabilityLaplaceExponentIsRealAndNonnegativeV1
    {E : Type} [MeasurableSpace E]
    (K : ℝ → Measure E) (hMass : ∀ s : ℝ, K s univ ≤ 1)
    (f : E → ℝ) (hf : Measurable f)
    (hf0 : ∀ s : ℝ, ∀ᵐ z ∂K s, 0 ≤ f z)
    (hf1 : ∀ s : ℝ, ∀ᵐ z ∂K s, f z ≤ 1)
    (k : ℂ)
    (hC : ∀ s : ℝ, 0 ≤ s →
      (∫ z, (↑(f z) : ℂ) ∂K s) = Complex.exp (-(↑s:ℂ) * k)) :
    k = (↑k.re : ℂ) ∧ 0 ≤ k.re ∧
    ∀ s : ℝ, 0 ≤ s → (∫⁻ z, ENNReal.ofReal (f z) ∂K s) =
      ENNReal.ofReal (Real.exp (-s*k.re)) := by
  have hFin (s : ℝ) : IsFiniteMeasure (K s) := ⟨(hMass s).trans_lt (by simp)⟩
  have hInt (s : ℝ) : Integrable f (K s) := by
    letI := hFin s
    apply (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    filter_upwards [hf0 s,hf1 s] with z h₀ h₁
    simpa [Real.norm_of_nonneg h₀] using h₁
  have hR (s : ℝ) (hs : 0 ≤ s) : (∫ z, f z ∂K s) = Real.exp (-s*k.re) := by
    have h := congrArg norm (hC s hs)
    rw [integral_complex_ofReal,Complex.norm_real,Real.norm_of_nonneg
      (integral_nonneg_of_ae (hf0 s)),Complex.norm_exp] at h
    simpa [Complex.mul_re] using h
  have hκ : k = (↑k.re : ℂ) := by
    apply complexExponentialSemigroupParameterUniqueV1
    intro s hs
    rw [← hC s hs,integral_complex_ofReal,hR s hs,Complex.ofReal_exp]
    push_cast
    ring
  have hLi (s : ℝ) (hs : 0 ≤ s) : (∫⁻ z, ENNReal.ofReal (f z) ∂K s) =
      ENNReal.ofReal (Real.exp (-s*k.re)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hInt s) (hf0 s),hR s hs]
  have hOne : ENNReal.ofReal (Real.exp (-k.re)) ≤ 1 := by
    have h := hLi 1 zero_le_one
    rw [neg_mul,one_mul] at h
    rw [← h]
    calc
      _ ≤ ∫⁻ _ : E, 1 ∂K 1 := by
        apply lintegral_mono_ae
        filter_upwards [hf1 1] with z hz
        simpa using ENNReal.ofReal_le_ofReal hz
      _ ≤ 1 := by simpa using hMass 1
  have hn : 0 ≤ k.re := by
    have hOne' : ENNReal.ofReal (Real.exp (-k.re)) ≤ ENNReal.ofReal 1 := by
      rw [ENNReal.ofReal_one]
      exact hOne
    have h := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (1 : ℝ))).mp hOne' 
    exact neg_nonpos.mp (Real.exp_le_one_iff.mp h)
  exact ⟨hκ,hn,hLi⟩

private theorem actualLadderPotentialRealLaplaceFromComplexExponentV1
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (U : Measure (NNReal × ℝ))
    (hX : IsRealLevyProcess P X) (hLm : ∀ t, Measurable (L t))
    (hMono : ∀ᵐ w ∂P, Monotone (fun r => L r w))
    (hU : ∀ B : Set (NNReal × ℝ), MeasurableSet B →
      U B = ∫⁻ s : ℝ in Ici 0, P {w | let t := inverseLocalTime L s.toNNReal w
        t ≠ ⊤ ∧ ((t.untopD 0),runningMaximum X (t.untopD 0) w) ∈ B} ∂volume)
    (kappa : ℂ → ℂ → ℂ)
    (hκ : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime L r w
        if t = ⊤ then 0 else Complex.exp
          (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
            b * (↑(runningMaximum X (t.untopD 0) w) : ℂ))) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*kappa a b)) :
    let cast : NNReal × ℝ → ℝ × ℝ := fun z => ((z.1 : ℝ),z.2)
    ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b →
      let k := kappa (↑a : ℂ) (↑b : ℂ)
      k = (↑k.re : ℂ) ∧ 0 ≤ k.re ∧
        (∫⁻ z, ENNReal.ofReal (Real.exp (-a*z.1-b*z.2)) ∂(Measure.map cast U)) =
          (ENNReal.ofReal k.re)⁻¹ := by
  classical
  dsimp only
  let cast : NNReal × ℝ → ℝ × ℝ := fun z => ((z.1 : ℝ),z.2)
  have hCast : Measurable cast :=
    (NNReal.continuous_coe.measurable.comp measurable_fst).prodMk measurable_snd
  obtain ⟨I,H,K,hI,hH,hKm,hAE,hKform,hKevents⟩ :=
    actualBivariateLadderKernelMeasurableV1 P X L hX hLm hMono
  have hUK (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) :
      Measure.map cast U B = ∫⁻ r : ℝ in Ici 0, K r B ∂volume := by
    rw [Measure.map_apply hCast hB,hU _ (hCast hB)]
    apply lintegral_congr
    intro r
    rw [hKevents r B hB]
    congr 1
  have hKMass (r : ℝ) : K r univ ≤ 1 := by
    rw [hKevents r univ MeasurableSet.univ]
    exact prob_le_one
  have hMax : ∀ᵐ w ∂P, ∀ t, 0 ≤ runningMaximum X t w := by
    filter_upwards [hX.2.1,hX.2.2.2.2] with w hz hw t
    obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
      (fun u => X u w) (fun u => (hw u).1) (fun u => by
        rcases (hw u).2 with h | h
        · subst u; exact ⟨X 0 w,by simp⟩
        · exact h) t
    have hBound : BddAbove ((fun u => X u w) '' Icc 0 t) :=
      ⟨b,fun y ⟨u,hu,hy⟩ => hy ▸ hb ⟨⟨u,hu⟩,rfl⟩⟩
    rw [← hz]
    exact le_csSup hBound ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
  have hKPos (r : ℝ) : ∀ᵐ z ∂K r, 0 ≤ z.1 ∧ 0 ≤ z.2 := by
    rw [ae_iff]
    have hB : MeasurableSet {z : ℝ × ℝ | ¬(0 ≤ z.1 ∧ 0 ≤ z.2)} :=
      ((measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_const measurable_snd)).compl
    rw [hKevents r _ hB,← measure_empty (μ := P)]
    apply measure_congr
    filter_upwards [hMax] with w hw
    apply propext
    change (_ ∧ ¬(0 ≤ _ ∧ 0 ≤ _)) ↔ False
    simp [hw]
  intro a b ha hb
  let k := kappa (↑a : ℂ) (↑b : ℂ)
  let f (z : ℝ × ℝ) : ℝ := Real.exp (-a*z.1-b*z.2)
  have hf : Measurable f := by dsimp only [f]; fun_prop
  have hf0 (r : ℝ) : ∀ᵐ z ∂K r, 0 ≤ f z := Eventually.of_forall (fun _ => Real.exp_nonneg _)
  have hf1 (r : ℝ) : ∀ᵐ z ∂K r, f z ≤ 1 := by
    filter_upwards [hKPos r] with z hz
    apply Real.exp_le_one_iff.mpr
    linarith [mul_nonneg ha hz.1,mul_nonneg hb hz.2]
  have hC (r : ℝ) (hr : 0 ≤ r) :
      (∫ z, (↑(f z) : ℂ) ∂K r) = Complex.exp (-(↑r:ℂ)*k) := by
    let S : Set Omega := {w | I (r,w) ≠ ⊤}
    let Y (w : Omega) := H (r,w)
    have hp : Measurable (fun w : Omega => (r,w)) := measurable_const.prodMk measurable_id
    have hY : Measurable Y := hH.comp hp
    have hS : MeasurableSet S := (((hI.comp hp) (measurableSet_singleton ⊤))).compl
    have hF : Measurable (fun z => (↑(f z) : ℂ)) := Complex.continuous_ofReal.measurable.comp hf
    change (∫ z, (↑(f z) : ℂ) ∂K r) = _
    rw [hKform r]
    change (∫ z, (↑(f z) : ℂ) ∂(Measure.map Y (P.restrict S))) = _
    rw [integral_map hY.aemeasurable hF.aestronglyMeasurable,← integral_indicator hS]
    have hc := hκ (↑a : ℂ) (↑b : ℂ) (by simpa using ha) (by simpa using hb) r.toNNReal
    rw [Real.coe_toNNReal r hr] at hc
    rw [← hc]
    apply integral_congr_ae
    filter_upwards [hAE] with w hw
    obtain ⟨hi,hYeq⟩ := hw r
    let t := inverseLocalTime L r.toNNReal w
    by_cases hk : t = ⊤
    · have hNot : w ∉ S := by
        change ¬ (I (r,w) ≠ ⊤)
        rw [hi]
        exact not_not_intro hk
      rw [indicator_of_notMem hNot]
      change 0 = if t = ⊤ then _ else _
      rw [if_pos hk]
    · have hMem : w ∈ S := by
        change I (r,w) ≠ ⊤
        rw [hi]
        exact hk
      rw [indicator_of_mem hMem]
      change (↑(f (H (r,w))) : ℂ) = if t = ⊤ then _ else _
      rw [if_neg hk,hYeq]
      unfold f
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
  obtain ⟨hReal,hNonneg,hTran⟩ := subprobabilityLaplaceExponentIsRealAndNonnegativeV1
    K hKMass f hf hf0 hf1 k hC
  exact ⟨hReal,hNonneg,
    integratedKilledSemigroupTestLaplaceV1 K hKm (Measure.map cast U) hUK
      (fun z => ENNReal.ofReal (f z)) hf.ennreal_ofReal k.re hNonneg (by intro s hs; simpa [neg_mul,mul_comm] using hTran s hs)⟩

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

theorem solution
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (U : Measure (NNReal × ℝ))
    (hX : IsRealLevyProcess P X) (hLm : ∀ t, Measurable (L t))
    (hMono : ∀ᵐ w ∂P, Monotone (fun r => L r w))
    (hU : ∀ B : Set (NNReal × ℝ), MeasurableSet B →
      U B = ∫⁻ s : ℝ in Ici 0, P {w | let t := inverseLocalTime L s.toNNReal w
        t ≠ ⊤ ∧ ((t.untopD 0),runningMaximum X (t.untopD 0) w) ∈ B} ∂volume)
    (kappa : ℂ → ℂ → ℂ)
    (hκ : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime L r w
        if t = ⊤ then 0 else Complex.exp
          (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
            b * (↑(runningMaximum X (t.untopD 0) w) : ℂ))) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*kappa a b)) :
    let cast : NNReal × ℝ → ℝ × ℝ := fun z => ((z.1 : ℝ),z.2)
    ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b →
      let k := kappa (↑a : ℂ) (↑b : ℂ)
      k = (↑k.re : ℂ) ∧ 0 ≤ k.re ∧
        (∫⁻ z, ENNReal.ofReal (Real.exp (-a*z.1-b*z.2)) ∂(Measure.map cast U)) =
          (ENNReal.ofReal k.re)⁻¹ := by
  classical
  letI : IsProbabilityMeasure P.completion := ⟨measure_univ (μ := P)⟩
  let pi : NullMeasurableSpace Omega P → Omega := fun w => w
  have hpi : Measurable pi := fun B hB => hB.nullMeasurableSet
  have hmap : Measure.map pi P.completion = P := by
    ext B hB
    rw [Measure.map_apply hpi hB]
    rfl
  let X' (t : NNReal) (w : NullMeasurableSpace Omega P) := X t w
  let L' (t : NNReal) (w : NullMeasurableSpace Omega P) := L t w
  have hX' : IsRealLevyProcess P.completion X' :=
    realLevyProcessPullsBackAlongMeasurePreservingV1 P P.completion pi ⟨hpi,hmap⟩ X hX
  have hLm' (t : NNReal) : Measurable (L' t) := (hLm t).comp hpi
  have hMono' : ∀ᵐ w ∂P.completion, Monotone (fun r => L' r w) := hMono
  obtain ⟨I,H,K,hI,hH,hK,hAE,_,_⟩ :=
    actualBivariateLadderKernelMeasurableV1 P.completion X' L' hX' hLm' hMono'
  have hκ' (a b : ℂ) (ha : 0 ≤ a.re) (hb : 0 ≤ b.re) (r : NNReal) :
      (∫ w : NullMeasurableSpace Omega P, let t := inverseLocalTime L' r w
        if t = ⊤ then 0 else Complex.exp
          (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
            b * (↑(runningMaximum X' (t.untopD 0) w) : ℂ))) ∂P.completion) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*kappa a b) := by
    let f (w : Omega) : ℂ := let t := inverseLocalTime L r w
      if t = ⊤ then 0 else Complex.exp
        (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          b * (↑(runningMaximum X (t.untopD 0) w) : ℂ)))
    let g (w : NullMeasurableSpace Omega P) : ℂ :=
      if I ((r : ℝ),w) = ⊤ then 0 else Complex.exp
        (-(a * (↑(H ((r : ℝ),w)).1 : ℂ) + b * (↑(H ((r : ℝ),w)).2 : ℂ)))
    have hg : Measurable g := by
      have hp : Measurable (fun w : NullMeasurableSpace Omega P => ((r : ℝ),w)) :=
        measurable_const.prodMk measurable_id
      have hH' := hH.comp hp
      refine Measurable.ite ((hI.comp hp) (measurableSet_singleton ⊤)) measurable_const (Measurable.cexp ?_)
      exact ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp hH'.fst)).add
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hH'.snd))).neg
    have hfg : f =ᵐ[P] fun w => g w := by
      have hAE' : ∀ᵐ w ∂P, ∀ s : ℝ,
          I (s,w) = inverseLocalTime L s.toNNReal w ∧
          H (s,w) = ((((inverseLocalTime L s.toNNReal w).untopD 0 : NNReal) : ℝ),
            runningMaximum X ((inverseLocalTime L s.toNNReal w).untopD 0) w) := hAE
      filter_upwards [hAE'] with w hw
      obtain ⟨hi,hh⟩ := hw (r : ℝ)
      have he : (r : ℝ).toNNReal = r := by simp
      rw [he] at hi hh
      simp only [f,g,hi,hh]
    have hf : AEStronglyMeasurable f P :=
      ((show NullMeasurable (fun w : Omega => g w) P from fun _ hs => hg hs).aemeasurable.aestronglyMeasurable).congr hfg.symm
    have htrans : (∫ w : NullMeasurableSpace Omega P, f w ∂P.completion) = ∫ w, f w ∂P := by
      let hle : m ≤ (inferInstance : MeasurableSpace (NullMeasurableSpace Omega P)) :=
        fun _ hs => hs.nullMeasurableSet
      have htrim : P.completion.trim hle = P := by
        apply @Measure.ext Omega m
        intro B hB
        exact (trim_measurableSet_eq (μ := P.completion) hle hB).trans rfl
      have hf' : AEStronglyMeasurable f (P.completion.trim hle) :=
        (congrArg (fun Q : @Measure Omega m => AEStronglyMeasurable f Q) htrim).mpr hf
      exact (integral_trim_ae hle hf').trans (congrArg (fun Q : Measure Omega => ∫ w, f w ∂Q) htrim)
    change (∫ w : NullMeasurableSpace Omega P, f w ∂P.completion) = _
    rw [htrans]
    exact hκ a b ha hb r
  exact actualLadderPotentialRealLaplaceFromComplexExponentV1 P.completion X' L' U
    hX' hLm' hMono' hU kappa hκ'

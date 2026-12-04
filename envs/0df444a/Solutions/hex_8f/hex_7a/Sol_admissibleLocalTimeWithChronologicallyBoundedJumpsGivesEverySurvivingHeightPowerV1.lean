-- Prove2me | solution 1 for admissibleLocalTimeWithChronologicallyBoundedJumpsGivesEverySurvivingHeightPowerV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T06:32:53.892066+00:00
-- url     : https://prove2.me/submissions/4e6cdda9-9336-47d4-b00c-53e7b4891e27

import Theorems.hex_c5.hex_21.Thm_actualAdmissibleLadderHasIndependentLifetimeModelOnCompletionV1
import Theorems.hex_76.hex_a0.Thm_actualSurvivingCappedChronologicalLadderHasEventuallyCappedHeightGridV1
import Theorems.hex_8c.hex_79.Thm_jointStoppedLawGivesIndependentSurvivingHeightPrefixMeasureV1
import Theorems.hex_f7.hex_08.Thm_bivariateSubordinatorEventuallyCappedHeightGridHasExponentialMomentV1
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Theorems.hex_23.hex_25.Thm_realLevyRunningMaximumPathwiseControlsV1
import Theorems.hex_c5.hex_ee.Thm_Kyprianou_Ch06_WorkerC_measurableInverseEvaluation
import Theorems.hex_1a.hex_1e.Thm_Kyprianou_Ch06_Bridges_randomMaximumAEMeasurableAllTimesV2

open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

private theorem measurableCappedHeightGridV1 (g : ℕ → ℕ → NNReal) (C : ℝ) :
    MeasurableSet {p : NNReal → ℝ | ∀ᶠ n : ℕ in atTop, ∀ i < n+1, p (g n (i+1))-p (g n i) ≤ C} := by
  let B (n i : ℕ) : Set (NNReal → ℝ) :=
    {p | p (g n (i+1))-p (g n i) ≤ C}
  have hB n i : MeasurableSet (B n i) := by
    have hm (j : ℕ) : Measurable (fun p : NNReal → ℝ => p (g n j)) := measurable_pi_apply _
    exact measurableSet_le ((hm (i+1)).sub (hm i)) measurable_const
  let U (b n : ℕ) := if b ≤ n then ⋂ i : Fin (n+1), B n i.val else univ
  have hU b n : MeasurableSet (U b n) := by
    by_cases h : b ≤ n
    · simp only [U,if_pos h]
      exact MeasurableSet.iInter (fun i => hB n i.val)
    · simp only [U,if_neg h]
      exact MeasurableSet.univ
  have hEq : {p : NNReal → ℝ | ∀ᶠ n : ℕ in atTop, ∀ i < n+1, p (g n (i+1))-p (g n i) ≤ C} =
      ⋃ b : ℕ, ⋂ n : ℕ, U b n := by
    ext p
    simp only [Set.mem_ofPred_eq,eventually_atTop,mem_iUnion,mem_iInter]
    apply exists_congr
    intro b
    constructor
    · intro hp n
      by_cases hn : b ≤ n
      · simpa only [U,hn,if_true,mem_iInter,B,Set.mem_ofPred_eq,Fin.forall_iff] using hp n hn
      · simp [U,hn]
    · intro hp n hn
      simpa only [U,hn,if_true,mem_iInter,B,Set.mem_ofPred_eq,Fin.forall_iff] using hp n
  rw [hEq]
  exact MeasurableSet.iUnion fun b => MeasurableSet.iInter (hU b)

theorem solution
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega) (X : NNReal → Omega → ℝ)
    (L : NNReal → Omega → NNReal) (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (J : ℝ) (hJ : 0 ≤ J)
    (hJump : ∀ᵐ w ∂ P, ∀ t : NNReal, 0 < t → ∀ z : ℝ,
      Tendsto (fun r => X r w) (nhdsWithin t (Iio t)) (𝓝 z) → X t w ≤ z+J) :
    ∀ r : NNReal, 0 < r → ∀ k : ℕ,
      Integrable (fun w => let tau := inverseLocalTime L r w
        if tau = ⊤ then (0:ℝ) else (runningMaximum X (tau.untopD 0) w)^k) P := by
  classical
  intro T hT k
  let Ωc := NullMeasurableSpace Omega P
  let R := P.completion
  letI : IsProbabilityMeasure R := ⟨measure_univ (μ := P)⟩
  let Xc (t : NNReal) (w : Ωc) := X t w
  let Lc (t : NNReal) (w : Ωc) := L t w
  let D (w : Ωc) := sSup ((fun t : NNReal => (Lc t w:WithTop NNReal)) '' univ)
  let A (w : Ωc) (s : NNReal) : WithTop NNReal × WithTop NNReal :=
    if (s:WithTop NNReal) < D w then
      ((((inverseLocalTime Lc s w).untopD 0:NNReal):WithTop NNReal),
        (runningMaximum Xc ((inverseLocalTime Lc s w).untopD 0) w).toNNReal) else (⊤,⊤)
  obtain ⟨hD,hA,Γ,mΓ,Q,Z,E,η,hQ,hZ,hZ0,hE,hη,hη0,hInd,hS,hJoint⟩ :=
    actualAdmissibleLadderHasIndependentLifetimeModelOnCompletionV1 P F X L hX hL
  letI : MeasurableSpace Γ := mΓ
  letI : IsProbabilityMeasure Q := hQ
  change Measurable D at hD
  change Measurable A at hA
  let V (w : Ωc) (t : NNReal) := (((A w (min t T)).2.untopD 0 : NNReal):ℝ)
  let W (w : Γ) (t : NNReal) := ((Z (min t T) w).2:ℝ)
  let S := D ⁻¹' Ioi (T:WithTop NNReal)
  let a := Q (E ⁻¹' Ioi (T:WithTop NNReal))
  have hSm : MeasurableSet S := hD measurableSet_Ioi
  have hVm : Measurable V := by
    apply measurable_pi_lambda
    intro t
    exact NNReal.continuous_coe.measurable.comp
      ((WithTop.measurable_untopD 0).comp (((measurable_pi_apply (min t T)).comp hA).snd))
  have hWm : Measurable W := measurable_pi_lambda _ fun t =>
    NNReal.continuous_coe.measurable.comp (hZ.1 (min t T)).snd
  have hLaw : (R.restrict S).map V = a • Q.map W :=
    jointStoppedLawGivesIndependentSurvivingHeightPrefixMeasureV1 R Q D E A Z hD hA hE
      hZ.1 hInd hJoint T
  have ha : a ≠ 0 := by
    change Q {w | (T:WithTop NNReal) < E w} ≠ 0
    rw [hS]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
  let h (n : ℕ) := T/((n+1:ℕ):NNReal)
  let g (n i : ℕ) : NNReal := (i:NNReal)*h n
  have hEnd n : g n (n+1) = T := by dsimp [g,h]; rw [mul_comm,div_mul_cancel₀ _ (by positivity)]
  have hGm (n : ℕ) : Monotone (g n) :=
    fun _ _ hij => mul_le_mul_of_nonneg_right (by exact_mod_cast hij) zero_le
  have hLe (n i : ℕ) (hi : i ≤ n+1) : g n i ≤ T := (hGm n hi).trans (hEnd n).le
  let Y (t : NNReal) (w : Ωc) := runningMaximum Xc ((inverseLocalTime Lc t w).untopD 0) w
  have hNonneg : ∀ᵐ w ∂ R, ∀ t : NNReal, 0 ≤ runningMaximum Xc t w :=
    (realLevyRunningMaximumPathwiseControlsV1 P X hX).mono fun _ hw => hw.2.2.2.1
  have hRep (w : Ωc) (hw : w ∈ S)
      (hn : ∀ t : NNReal, 0 ≤ runningMaximum Xc t w) (t : NNReal) (ht : t ≤ T) :
      V w t = Y t w := by
    have hw' : (T:WithTop NNReal) < D w := hw
    have ht' : (t:WithTop NNReal) ≤ T := by exact_mod_cast ht
    have hlt : (t:WithTop NNReal) < D w := ht'.trans_lt hw'
    simp only [V,min_eq_left ht,A,if_pos hlt,WithTop.untopD_coe]
    exact Real.coe_toNNReal _ (hn _)
  let C := 2*J+1
  let B : Set (NNReal → ℝ) := {p | ∀ᶠ n : ℕ in atTop, ∀ i < n+1,
    p (g n (i+1))-p (g n i) ≤ C}
  have hBm : MeasurableSet B := measurableCappedHeightGridV1 g C
  have hCapR : ∀ᵐ w ∂ (R.restrict S), V w ∈ B := by
    rw [ae_restrict_iff' hSm]
    have hx0 : ∀ᵐ w ∂ R, Xc 0 w = 0 := hX.2.1
    have hCad : ∀ᵐ w ∂ R, ∀ t : NNReal,
        ContinuousWithinAt (fun u => Xc u w) (Ici t) t ∧
        (t=0 ∨ ∃ l : ℝ, Tendsto (fun u => Xc u w) (𝓝[<] t) (𝓝 l)) := hX.2.2.2.2
    have hLoc : ∀ᵐ w ∂ R, Monotone (fun t => Lc t w) ∧ HasLocalTimeSupportAtMaximum Xc Lc w :=
      hL.2.2.2.1.mono fun _ hw => ⟨hw.2.1,hw.2.2⟩
    have hJc : ∀ᵐ w ∂ R, ∀ t : NNReal, 0 < t → ∀ z : ℝ,
      Tendsto (fun u => Xc u w) (𝓝[<] t) (𝓝 z) → Xc t w ≤ z+J := hJump
    filter_upwards [hx0,hCad,hLoc,hJc,hNonneg] with w h0 hcad hl hj hn hw
    have ht : inverseLocalTime Lc T w ≠ ⊤ :=
      (Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity Lc w).2 T |>.mp hw
    have hC := (actualSurvivingCappedChronologicalLadderHasEventuallyCappedHeightGridV1
      Xc Lc w h0 hcad hl.2 hl.1 J hJ hj T ht).2
    change ∀ᶠ n : ℕ in atTop, ∀ i < n+1, V w (g n (i+1))-V w (g n i) ≤ C
    filter_upwards [hC] with n hcn i hi
    rw [hRep w hw hn _ (hLe n (i+1) (Nat.succ_le_of_lt hi)),
      hRep w hw hn _ (hLe n i hi.le)]
    exact hcn i hi
  have hCapQ : ∀ᵐ w ∂ Q, W w ∈ B := by
    rw [ae_iff] at hCapR ⊢
    change R.restrict S (V ⁻¹' Bᶜ) = 0 at hCapR
    change Q (W ⁻¹' Bᶜ) = 0
    have he := congrArg (fun μ : Measure (NNReal → ℝ) => μ Bᶜ) hLaw
    rw [Measure.map_apply hVm hBm.compl,Measure.smul_apply,smul_eq_mul,
      Measure.map_apply hWm hBm.compl,hCapR] at he
    exact (mul_eq_zero.mp he.symm).resolve_left ha
  have hCapZ : ∀ᵐ w ∂ Q, ∀ᶠ n : ℕ in atTop, ∀ i < n+1,
       ((Z (g n (i+1)) w).2:ℝ)-((Z (g n i) w).2:ℝ) ≤ C := by
    filter_upwards [hCapQ] with w hw
    change ∀ᶠ n : ℕ in atTop, ∀ i < n+1, W w (g n (i+1))-W w (g n i) ≤ C at hw
    filter_upwards [hw] with n hn i hi
    simpa only [W,min_eq_left (hLe n _ (Nat.succ_le_of_lt hi)),
      min_eq_left (hLe n _ hi.le)] using hn i hi
  have hExp := bivariateSubordinatorEventuallyCappedHeightGridHasExponentialMomentV1
    Q Z hZ hZ0 T hT C (by dsimp [C]; positivity) hCapZ
  have hPow : Integrable (fun w => (W w T)^k) Q := by
    apply (hExp.const_mul (k.factorial:ℝ)).mono'
      (((measurable_pi_apply T).comp hWm).pow_const k).aestronglyMeasurable
    exact Eventually.of_forall fun w => by
      have hn : 0 ≤ ((Z T w).2:ℝ) := NNReal.coe_nonneg _
      change ‖((Z (min T T) w).2:ℝ)^k‖ ≤ (k.factorial:ℝ) * Real.exp ((Z T w).2:ℝ)
      rw [min_self,Real.norm_of_nonneg (pow_nonneg hn _),mul_comm]
      exact (div_le_iff₀ (by positivity : 0 < (k.factorial:ℝ))).mp
        (Real.pow_div_factorial_le_exp _ hn k)
  let f (p : NNReal → ℝ) := (p T)^k
  have hf : Measurable f := (measurable_pi_apply T).pow_const k
  have hIQ := (integrable_map_measure hf.aestronglyMeasurable hWm.aemeasurable).mpr hPow
  have hIR := hIQ.smul_measure (measure_ne_top Q _ : a ≠ ⊤)
  rw [← hLaw] at hIR
  have hIV := (integrable_map_measure hf.aestronglyMeasurable hVm.aemeasurable).mp hIR
  have hIR' : Integrable (S.indicator (fun w => (V w T)^k)) R :=
    (integrable_indicator_iff hSm).mpr hIV
  have hActual : Integrable (fun w : Ωc => let t := inverseLocalTime Lc T w
    if t = ⊤ then (0:ℝ) else (runningMaximum Xc (t.untopD 0) w)^k) R := by
    apply hIR'.congr
    filter_upwards [hNonneg] with w hw
    have he : w ∈ S ↔ inverseLocalTime Lc T w ≠ ⊤ :=
      (Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity Lc w).2 T
    by_cases hs : w ∈ S
    · simp [hs,he.mp hs,hRep w hs hw _ le_rfl,Y]
    · have htop : inverseLocalTime Lc T w = ⊤ := by simpa using mt he.mpr hs
      simp [hs,htop]
  let π : Ωc → Omega := fun w => w
  have hπ : Measurable π := fun _ hA => hA.nullMeasurableSet
  have hMap : R.map π = P := by
    ext A hA
    rw [Measure.map_apply hπ hA]
    rfl
  let U (w : Omega) := inverseLocalTime L T w
  let f (w : Omega) := if U w = ⊤ then (0:ℝ) else (runningMaximum X ((U w).untopD 0) w)^k
  have hLm (t : NNReal) : Measurable (L t) := (hL.2.2.1 t).mono (hL.1.2 t) le_rfl
  obtain ⟨G,hG,hh⟩ := Kyprianou.Ch06.WorkerC.measurableInverseEvaluation
    (fun (_ : NNReal) (_ : Omega) => (0:ℝ)) L (fun _ => measurable_const) hLm T
  have hAE : (fun w => (G w).1) =ᵐ[P] U :=
    hL.2.2.2.1.mono fun w hw => (hh w hw.2.1 (fun _ => continuousWithinAt_const)).1
  let f' (w : Omega) := if (G w).1 = ⊤ then (0:ℝ)
    else (runningMaximum X ((G w).1.untopD 0) w)^k
  have hF' : AEMeasurable f' P := by
    let a (w : Omega) := (runningMaximum X ((G w).1.untopD 0) w)^k
    have hA : AEMeasurable a P :=
      (Kyprianou.Ch06.Bridges.randomMaximumAEMeasurableAllTimesV2 P X hX
        (fun w => (G w).1.untopD 0) ((WithTop.measurable_untopD 0).comp hG.fst).aemeasurable).pow_const k
    let g (w : Omega) := if (G w).1 = ⊤ then (0:ℝ) else hA.mk a w
    have hg : Measurable g := Measurable.ite (hG.fst (measurableSet_singleton ⊤))
      measurable_const hA.measurable_mk
    exact hg.aemeasurable.congr (hA.ae_eq_mk.symm.mono fun w hw => by simp [g,f',hw,a])
  have hF : AEMeasurable f P := hF'.congr (hAE.mono fun w hw => by simp [f',f,hw])
  have hFMap : AEStronglyMeasurable f (R.map π) := by rw [hMap]; exact hF.aestronglyMeasurable
  have hI := (integrable_map_measure hFMap hπ.aemeasurable).2
    (show Integrable (f ∘ π) R from hActual)
  rwa [hMap] at hI

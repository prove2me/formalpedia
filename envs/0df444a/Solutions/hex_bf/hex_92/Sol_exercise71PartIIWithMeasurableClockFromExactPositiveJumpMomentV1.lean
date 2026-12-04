-- Prove2me | solution 1 for exercise71PartIIWithMeasurableClockFromExactPositiveJumpMomentV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T06:12:00.463137+00:00
-- url     : https://prove2.me/submissions/cc71e1b6-7f0b-4793-b199-2e6a3449bba4

import Theorems.hex_33.hex_28.Thm_realLevyIntegerPrefixMomentBoundWithMeasurablePathProxyV1
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_1a.hex_1e.Thm_Kyprianou_Ch06_Bridges_randomMaximumAEMeasurableAllTimesV2
import Theorems.hex_06.hex_14.Thm_Kyprianou_Ch06_Bridges_finiteCylindersImplyPathIndependence
import Theorems.hex_2a.hex_a7.Thm_unitSupremumPowerMomentFromPositiveLargeLevyJumpsV1
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false
private theorem powerMomentFromCountableSlicesAndSummableWeightsV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (Z : Omega → ℝ) (hZ : AEMeasurable Z P) (hZ0 : 0 ≤ᵐ[P] Z)
    (A : ℕ → Set Omega) (hA : ∀ j, MeasurableSet (A j))
    (B : ℕ → Omega → ℝ) (hB : ∀ j, Measurable (B j))
    (n : ℕ) (hn : 0 < n) (u : ℕ → ℝ) (hu : ∀ j, 0 ≤ u j) (hSum : Summable u)
    (hCover : ∀ᵐ w ∂P, Z w = 0 ∨ ∃ j, w ∈ A j ∧ Z w ≤ B j w)
    (hInt : ∀ j, (∫⁻ w in A j, ENNReal.ofReal (B j w ^ n) ∂P) ≤ ENNReal.ofReal (u j)) :
    Integrable (fun w => Z w ^ n) P := by
  refine ⟨(hZ.pow_const n).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (hZ0.mono fun _ hw => pow_nonneg hw _)]
  let lim (j : ℕ) (w : Omega) : ℝ≥0∞ := (A j).indicator (fun z => ENNReal.ofReal (B j z ^ n)) w
  have hLm (j : ℕ) : Measurable (lim j) := ((hB j).pow_const n |>.ennreal_ofReal).indicator (hA j)
  have hLe : ∀ᵐ w ∂P, ENNReal.ofReal (Z w ^ n) ≤ ∑' j, lim j w := by
    filter_upwards [hCover,hZ0] with w hc hw
    rcases hc with h | ⟨j,hj,hjB⟩
    · simp [h,hn.ne']
    · have hh : ENNReal.ofReal (Z w ^ n) ≤ lim j w := by
        rw [show lim j w = ENNReal.ofReal (B j w ^ n) from indicator_of_mem hj _]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hw hjB _)
      exact hh.trans (ENNReal.le_tsum j)
  apply (lintegral_mono_ae hLe).trans_lt
  rw [lintegral_tsum (fun j => (hLm j).aemeasurable)]
  have hl : (∑' j, ∫⁻ w, lim j w ∂P) ≤ ∑' j, ENNReal.ofReal (u j) := by
    apply ENNReal.tsum_le_tsum
    intro j
    rw [show lim j = (A j).indicator (fun z => ENNReal.ofReal (B j z ^ n)) from rfl,lintegral_indicator (hA j)]
    exact hInt j
  apply hl.trans_lt
  rw [← ENNReal.ofReal_tsum_of_nonneg hu hSum]
  exact ENNReal.ofReal_lt_top
private theorem polynomialTimesNegativeExponentialSummableV1 (q : ℝ) (hq : 0 < q) (n : ℕ) :
    Summable (fun j : ℕ => ((j:ℝ)+1)^n * Real.exp (-q*(j:ℝ))) := by
  let r := Real.exp (-q)
  have hr0 : 0 < r := Real.exp_pos _
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg hr0.le]
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos hq)
  have h := summable_pow_mul_geometric_of_norm_lt_one n hr
  have h' := (summable_nat_add_iff 1).mpr h
  have he (j : ℕ) : Real.exp (-q * (j:ℝ)) = r^j := by
    dsimp only [r]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  refine (h'.mul_left r⁻¹).congr fun j => ?_
  simp only [Nat.cast_add,Nat.cast_one,he,pow_succ]
  field_simp [hr0.ne']
theorem solution
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (b : ℝ) (sigma2 : NNReal) (Pi : Measure ℝ)
    (hT : IsLevyKhintchineTriplet P X b sigma2 Pi)
    (n : ℕ) (hn : 1 ≤ n)
    (hMoment : (∫⁻ x : ℝ in Ioi 1, ENNReal.ofReal (x^n) ∂Pi) < ⊤)
    (e : ℝ → Omega → NNReal)
    (he : ∀ q : ℝ, 0 < q → AEMeasurable (e q) P)
    (hE : ∀ q : ℝ, 0 < q →
       (∀ t : NNReal, P {w | t < e q w} =
         ENNReal.ofReal (Real.exp (-q*(t:ℝ)))) ∧
       (∀ (m : ℕ) (ts : Fin m → NNReal) (A : Fin m → Set ℝ) (B : Set NNReal),
         (∀ i, MeasurableSet (A i)) → MeasurableSet B →
         P {w | e q w ∈ B ∧ ∀ i, X (ts i) w ∈ A i} =
         P {w | e q w ∈ B} * P {w | ∀ i, X (ts i) w ∈ A i})) :
    ∀ q : ℝ, 0 < q → Integrable (fun w => (runningMaximum X (e q w) w)^n) P := by
  classical
  intro q hq
  obtain ⟨hLaw,hInd⟩ := hE q hq
  have hUnit := unitSupremumPowerMomentFromPositiveLargeLevyJumpsV1 P X b sigma2 Pi hX hT n hn hMoment
  obtain ⟨M,hM,hExact,hPrefix⟩ :=
    realLevyIntegerPrefixMomentBoundWithMeasurablePathProxyV1 P X hX n hn
  let eQ := e q
  have he := he q hq
  let E := he.mk eQ
  have hE : Measurable E := he.measurable_mk
  have heq : E =ᵐ[P] eQ := he.ae_eq_mk.symm
  let path (w : Omega) (t : NNReal) := X t w
  have hp : Measurable path := measurable_pi_lambda _ hX.1
  have hEi (m : ℕ) (ts : Fin m → NNReal) (A : Fin m → Set ℝ) (B : Set NNReal)
      (hA : ∀ i, MeasurableSet (A i)) (hB : MeasurableSet B) :
      P {w | E w ∈ B ∧ ∀ i, X (ts i) w ∈ A i} =
        P {w | E w ∈ B} * P {w | ∀ i, X (ts i) w ∈ A i} := by
    have h1 : P {w | E w ∈ B ∧ ∀ i, X (ts i) w ∈ A i} =
        P {w | eQ w ∈ B ∧ ∀ i, X (ts i) w ∈ A i} := by
      apply measure_congr
      filter_upwards [heq] with w hw
      change (E w ∈ B ∧ ∀ i, X (ts i) w ∈ A i) =
        (eQ w ∈ B ∧ ∀ i, X (ts i) w ∈ A i)
      rw [hw]
    have h2 : P {w | E w ∈ B} = P {w | eQ w ∈ B} := by
      apply measure_congr
      filter_upwards [heq] with w hw
      change (E w ∈ B) = (eQ w ∈ B)
      rw [hw]
    rw [h1,h2]
    exact hInd m ts A B hA hB
  have hPathInd : IndepFun E path P :=
    Bridges.finiteCylindersImplyPathIndependence P X E hX.1 hE hEi
  let S (j : ℕ) : Set NNReal := Ioc (j:NNReal) ((j+1:ℕ):NNReal)
  let A (j : ℕ) := E ⁻¹' S j
  let B (j : ℕ) (w : Omega) := M (j+1) (path w)
  let Z (w : Omega) := runningMaximum X (E w) w
  let I := ∫⁻ w, ENNReal.ofReal ((runningMaximum X 1 w)^n) ∂P
  have hI : I < ⊤ := by
    have hh := hUnit.hasFiniteIntegral
    apply lt_of_le_of_lt _ (hasFiniteIntegral_iff_enorm.mp hh)
    exact lintegral_mono (fun w => by
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _))
  have hA (j : ℕ) : MeasurableSet (A j) := hE measurableSet_Ioc
  have hB (j : ℕ) : Measurable (B j) :=
    (hM (j+1)).comp hp
  have hZ : AEMeasurable Z P :=
    Bridges.randomMaximumAEMeasurableAllTimesV2 P X hX E hE.aemeasurable
  have hPosZ : 0 ≤ᵐ[P] Z := by
    filter_upwards [hX.2.1,hX.2.2.2.2] with w hz hc
    have hb := AvramDividend.Classical.one_sided_limits_bddAbove_Icc (path w)
      (fun u => (hc u).1) (fun u => by
        rcases (hc u).2 with h|h
        · subst u; exact ⟨X 0 w,by simp⟩
        · exact h) (E w)
    change 0 ≤ sSup (path w '' Icc 0 (E w))
    rw [← hz]
    refine le_csSup ?_ ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
    obtain ⟨c,hc⟩ := hb
    exact ⟨c,fun y ⟨u,hu,hy⟩ => hy ▸ hc ⟨⟨u,hu⟩,rfl⟩⟩
  have hCover : ∀ᵐ w ∂P, Z w = 0 ∨ ∃ j, w ∈ A j ∧ Z w ≤ B j w := by
    filter_upwards [hX.2.1,hX.2.2.2.2,hExact] with w hz hc hExactw
    by_cases h0 : E w = 0
    · left
      simp [Z,runningMaximum,h0,hz]
    · right
      have hex : ∃ j : ℕ, E w ≤ ((j+1:ℕ):NNReal) := by
        obtain ⟨m,hm⟩ := exists_nat_ge (E w)
        exact ⟨m,hm.trans (by exact_mod_cast (Nat.le_succ m))⟩
      let j := Nat.find hex
      have hu : E w ≤ ((j+1:ℕ):NNReal) := Nat.find_spec hex
      have hl : (j:NNReal) < E w := by
        cases hJ : j with
        | zero => simpa [hJ] using (zero_lt_iff.mpr h0)
        | succ m =>
          apply lt_of_not_ge
          intro hbad
          have hbad' : E w ≤ ((m+1:ℕ):NNReal) := by
            simpa [hJ,Nat.succ_eq_add_one] using hbad
          have hl := Nat.find_min' hex hbad'
          rw [show Nat.find hex = m+1 from hJ] at hl
          omega
      have hb := AvramDividend.Classical.one_sided_limits_bddAbove_Icc (path w)
        (fun u => (hc u).1) (fun u => by
          rcases (hc u).2 with h|h
          · subst u; exact ⟨X 0 w,by simp⟩
          · exact h) (((j+1):ℕ):NNReal)
      refine ⟨j,⟨hl,hu⟩,?_⟩
      change sSup (path w '' Icc 0 (E w)) ≤ M (j+1) (path w)
      rw [hExactw (j+1),runningMaximum]
      have hs : (path w '' Icc 0 (E w)).Nonempty := by
        exact ⟨path w 0,mem_image_of_mem _ ⟨le_rfl,zero_le⟩⟩
      have hb' : BddAbove (path w '' Icc 0 (((j+1):ℕ):NNReal)) := by
        obtain ⟨c,hc'⟩ := hb
        exact ⟨c,fun y ⟨u,hu',hy⟩ => hy ▸ hc' ⟨⟨u,hu'⟩,rfl⟩⟩
      apply csSup_le hs
      rintro _ ⟨t,ht,rfl⟩
      exact le_csSup hb' (mem_image_of_mem _ ⟨ht.1,ht.2.trans hu⟩)
  let u (j : ℕ) := I.toReal * (((j:ℝ)+1)^(n+1) * Real.exp (-q*(j:ℝ)))
  have hu0 (j : ℕ) : 0 ≤ u j := by dsimp [u]; positivity
  have huSum : Summable u := (polynomialTimesNegativeExponentialSummableV1 q hq (n+1)).mul_left _
  have hSlice (j : ℕ) : (∫⁻ w in A j, ENNReal.ofReal ((B j w)^n) ∂P) ≤ ENNReal.ofReal (u j) := by
    let J : NNReal → ℝ≥0∞ := (S j).indicator (fun _ => 1)
    let F (f : NNReal → ℝ) := ENNReal.ofReal ((M (j+1) f)^n)
    have hJ : Measurable J := measurable_const.indicator measurableSet_Ioc
    have hF : Measurable F := ((hM (j+1)).pow_const _).ennreal_ofReal
    have hJInt : (∫⁻ w, J (E w) ∂P) = P (A j) := by
      have he : (fun w => J (E w)) = (A j).indicator (fun _ => (1:ℝ≥0∞)) := by
        funext w; by_cases h : E w ∈ S j <;> simp [J,A,h]
      rw [he,lintegral_indicator (hA j),lintegral_one,Measure.restrict_apply_univ]
    have hFInt := hPrefix (j+1)
    have hpA : P (A j) ≤ ENNReal.ofReal (Real.exp (-q*(j:ℝ))) := by
      calc
        _ ≤ P {w | (j:NNReal) < E w} := measure_mono (fun w hw => hw.1)
        _ = P {w | (j:NNReal) < eQ w} := by
          apply measure_congr
          filter_upwards [heq] with w hw
          change ((j:NNReal) < E w) = ((j:NNReal) < eQ w)
          rw [hw]
        _ = _ := by simpa using hLaw (j:NNReal)
    have hFactor :
        (∫⁻ w in A j, ENNReal.ofReal ((B j w)^n) ∂P) =
          P (A j) * ∫⁻ w, F (path w) ∂P := by
      have h := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
        (hJ.comp hE) (hF.comp hp) (hPathInd.comp hJ hF)
      change (∫⁻ w, J (E w) * F (path w) ∂P) =
        (∫⁻ w, J (E w) ∂P) * ∫⁻ w, F (path w) ∂P at h
      rw [hJInt] at h
      rw [← lintegral_indicator (hA j)]
      convert h using 2
      funext w
      by_cases ht : E w ∈ S j <;> simp [J,F,B,A,ht]
    rw [hFactor]
    calc
      _ ≤ ENNReal.ofReal (Real.exp (-q*(j:ℝ))) * (ENNReal.ofReal ((((j+1:ℕ):ℝ))^(n+1)) * I) := by
        gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_toReal (ne_of_lt hI),← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
        congr 1
        push_cast
        ring
  have H := powerMomentFromCountableSlicesAndSummableWeightsV1 P Z hZ hPosZ A hA B hB
    n hn u hu0 huSum hCover hSlice
  exact H.congr (heq.mono (fun w hw => by simp only [Z,hw,eQ]))

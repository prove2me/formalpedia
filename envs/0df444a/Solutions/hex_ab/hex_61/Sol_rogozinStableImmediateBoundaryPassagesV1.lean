-- Prove2me | solution 1 for rogozinStableImmediateBoundaryPassagesV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T21:13:57.378441+00:00
-- url     : https://prove2.me/submissions/6027bc65-95f7-4fb8-9450-1763534a20d5

import Theorems.hex_62.hex_b2.Thm_Kyprianou_Ch06_strictUpperEntranceAEMeasurable
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_ef.hex_16.Def_Kyprianou_Ch07_StableTwoSidedExitObservables
import Mathlib
import Theorems.hex_34.hex_ce.Thm_Kyprianou_Ch02_subordinatorMarginalNecessityV1
import Theorems.hex_57.hex_2a.Thm_Kyprianou_Ch05_WorkerG_reflectedProcessLK
import Theorems.hex_07.hex_b3.Thm_Kyprianou_Ch06_Bridges_realLevyProcessToLeanLevyAEV1
import Theorems.hex_1a.hex_3d.Thm_Kyprianou_Ch06_WorkerC_positiveEntranceZeroOne
import Theorems.hex_43.hex_f0.Thm_Kyprianou_Ch07_Bridges_commonRepresentativeWithTriplet
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06 Kyprianou.Ch07
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem rbStableStrictPos {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : NNReal → Ω → ℝ)
    (a b : ℝ) (v : NNReal) (Pi : Measure ℝ)
    (hX : IsRealLevyProcess P X)
    (hPi : IsLevyKhintchineTriplet P X b v Pi) (hPosPi : 0 < Pi (Ioi 0))
    (hStable : ∀ t : NNReal, 0 < t → ∀ B : Set ℝ, MeasurableSet B →
      P {w | X t w ∈ B} = P {w | ((t:ℝ) ^ (1/a))*X 1 w ∈ B}) :
    ∀ t : NNReal, 0 < t → P {w | 0 < X t w} = P {w | 0 < X 1 w} ∧
      0 < P {w | 0 < X 1 w} := by
  have hShear (t : NNReal) (ht : 0 < t) :
      P {w | 0 < X t w} = P {w | 0 < X 1 w} := by
    have h := hStable t ht (Ioi (0:ℝ)) measurableSet_Ioi
    have htR : 0 < (t:ℝ) := by exact_mod_cast ht
    have hs : 0 < (t:ℝ)^(1/a) := Real.rpow_pos_of_pos htR _
    change P {w | 0 < X t w} = P {w | 0 < ((t:ℝ)^(1/a))*X 1 w} at h
    rw [h]
    congr 1
    ext w
    simp only [Set.mem_ofPred_eq]
    exact (mul_pos_iff_of_pos_left hs)
  have hP : 0 < P {w | 0 < X 1 w} := by
    by_contra! hBad
    have hzero : P {w | 0 < X 1 w} = 0 := le_antisymm hBad (zero_le)
    have hPos0 (t : NNReal) : P {w | 0 < X t w} = 0 := by
      by_cases ht : t=0
      · subst t
        have hE : {w | 0 < X 0 w} =ᵐ[P] (∅ : Set Ω) := by
          filter_upwards [hX.2.1] with w hw
          change (0 < X 0 w) = False
          simp [hw]
        rw [measure_congr hE, measure_empty]
      · rw [hShear t (zero_lt_iff.mpr ht),hzero]
    have hMarg (t : NNReal) : ∀ᵐ w ∂P, 0 ≤ -X t w := by
      rw [ae_iff]
      have he : {w | ¬0 ≤ -X t w} = {w | 0 < X t w} := by ext w; simp
      rw [he,hPos0 t]
    obtain ⟨Y,T,hY,hYm,hYX,hB,hV,hTP,hLK⟩ :=
      Kyprianou.Ch07.Bridges.commonRepresentativeWithTriplet P X b v Pi hX hPi
    obtain ⟨Z,hZ,hZm,hZNeg⟩ := Kyprianou.Ch06.Bridges.realLevyProcessToLeanLevyAEV1
      P (fun t w => -X t w) (Kyprianou.Ch07.realLevyProcessNegation P X hX)
    have hM (t : NNReal) : ∀ᵐ w ∂P, 0 ≤ Z t w := by
      filter_upwards [hMarg t,hZNeg] with w hw he
      rw [he t]
      exact hw
    let U : LevyKhintchineTriple := ⟨-T.drift,T.gaussianVariance,
      T.levyMeasure.map (fun z => -z),
      Kyprianou.Ch05.WorkerG.reflectLevyMeasure T.levyMeasure T.levyMeasure_isLevyMeasure⟩
    have hU (t : NNReal) (u : ℝ) : charFun (P.map (Z t)) u =
      Complex.exp (((t:ℝ):ℂ) * Kyprianou.Ch01.levyTripleExponent U u) := by
      have he : Z t =ᵐ[P] (fun w => -Y t w) := by
        filter_upwards [hYX,hZNeg] with w hw hz
        rw [hz t,hw t]
      rw [Measure.map_congr he]
      exact Kyprianou.Ch05.WorkerG.reflectedProcessLK P Y hY T hLK t u
    let sig := NNReal.sqrt U.gaussianVariance
    have hs : sig^2 = U.gaussianVariance := NNReal.sq_sqrt _
    have hU' : ∀ (t : NNReal) (u : ℝ), charFun (P.map (Z t)) u =
        Complex.exp (((t:ℝ):ℂ) * Kyprianou.Ch01.levyTripleExponent
          ⟨-T.drift,sig^2,U.levyMeasure,U.levyMeasure_isLevyMeasure⟩ u) := by
      intro t u
      rw [hs]
      exact hU t u
    have hVan := (Kyprianou.Ch02.subordinatorMarginalNecessityV1
      T.drift sig U.levyMeasure U.levyMeasure_isLevyMeasure P Z hZ hU' hM).1
    change (T.levyMeasure.map (fun z : ℝ => -z)) (Iio 0) = 0 at hVan
    rw [Measure.map_apply measurable_neg measurableSet_Iio,
      show (fun z : ℝ => -z) ⁻¹' Iio 0 = Ioi 0 by ext z; simp,hTP] at hVan
    exact hPosPi.ne' hVan
  exact fun t ht => ⟨hShear t ht,hP⟩

private theorem rbEntrance {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : NNReal → Ω → ℝ)
    (hX : IsRealLevyProcess P X) (c : ENNReal) (hc : 0 < c)
    (hPos : ∀ t : NNReal, 0 < t → c ≤ P {w | 0 < X t w}) :
    P {w | firstEntranceTime X 0 (Ioi 0) w = 0} = 1 := by
  let d (n : ℕ) : NNReal := ((n:NNReal)+1)⁻¹
  have hdp (n : ℕ) : 0 < d n := by unfold d; positivity
  have hdA : Antitone d := by
    intro n m hn
    have hdn : (0:NNReal) < (n:NNReal)+1 := by positivity
    have hdm : (0:NNReal) < (m:NNReal)+1 := by positivity
    have hnm : (n:NNReal)+1 ≤ (m:NNReal)+1 := by exact_mod_cast Nat.succ_le_succ hn
    exact (inv_le_inv₀ hdm hdn).mpr hnm
  have hdSmall (v : NNReal) (hv : 0 < v) : ∃ n, d n < v := by
    have hvR : 0 < (v:ℝ) := by exact_mod_cast hv
    obtain ⟨n,hn⟩ := exists_nat_gt ((v:ℝ)⁻¹)
    refine ⟨n,?_⟩
    have hn1 : (v:ℝ)⁻¹ < (n:ℝ)+1 := by linarith
    have hnp : 0 < (n:ℝ)+1 := by positivity
    have hp : 1 < ((n:ℝ)+1)*(v:ℝ) := (div_lt_iff₀ hvR).1 (by simpa only [one_div] using hn1)
    apply NNReal.coe_lt_coe.mp
    rw [show (d n:ℝ) = ((n:ℝ)+1)⁻¹ by
      simp only [d,NNReal.coe_inv,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one]]
    have hfin : (1:ℝ)/((n:ℝ)+1) < (v:ℝ) := (div_lt_iff₀ hnp).mpr
      (by simpa only [mul_comm] using hp)
    simpa only [one_div] using hfin
  let A (n : ℕ) : Set Ω := {w | 0 < X (d n) w}
  let E (n : ℕ) : Set Ω := ⋃ m : ℕ, ⋃ _ : n ≤ m, A m
  have hMeasA (n : ℕ) : MeasurableSet (A n) := measurableSet_lt measurable_const (hX.1 _)
  have hMeasE (n : ℕ) : MeasurableSet (E n) :=
    MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => hMeasA m
  have hAnti : Antitone E := by
    intro m n hmn w hw
    rcases mem_iUnion.mp hw with ⟨k,hk⟩
    rcases mem_iUnion.mp hk with ⟨hnk,h⟩
    exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hmn.trans hnk,h⟩⟩
  have hE (n : ℕ) : c ≤ P (E n) :=
    (hPos (d n) (hdp n)).trans (measure_mono
      (fun w hw => mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨le_rfl,hw⟩⟩))
  have hLarge : c ≤ P (⋂ n, E n) := by
    rw [hAnti.measure_iInter (fun i => (hMeasE i).nullMeasurableSet) ⟨0,measure_ne_top _ _⟩]
    exact le_iInf hE
  have hSub : (⋂ n, E n) ⊆ {w | firstEntranceTime X 0 (Ioi 0) w = 0} := by
    intro w hw
    let T := firstEntranceTime X 0 (Ioi 0) w
    have hT (n : ℕ) : T ≤ (↑(d n) : WithTop NNReal) := by
      rcases mem_iUnion.mp (mem_iInter.mp hw n) with ⟨m,hm⟩
      rcases mem_iUnion.mp hm with ⟨hnm, hwm⟩
      have hv : (↑(d m):WithTop NNReal) ∈
          (fun t : NNReal => (t:WithTop NNReal)) '' {t : NNReal | 0 < t ∧ 0+X t w ∈ Ioi (0:ℝ)} :=
        mem_image_of_mem _ ⟨hdp m,by simpa only [zero_add,mem_Ioi] using (show 0 < X (d m) w from hwm)⟩
      exact (sInf_le hv).trans (WithTop.coe_le_coe.mpr (hdA hnm))
    change T = 0
    cases h : T with
    | top => exact (WithTop.not_top_le_coe (d 0) (h ▸ hT 0)).elim
    | coe v =>
      have hv : v = 0 := by
        by_contra hvn
        obtain ⟨n,hn⟩ := hdSmall v (zero_lt_iff.mpr hvn)
        have hnon : v ≤ d n := WithTop.coe_le_coe.mp (h ▸ hT n)
        exact hn.not_ge hnon
      simp [hv]
  have hgt := hc.trans_le (hLarge.trans (measure_mono hSub))
  rcases Kyprianou.Ch06.WorkerC.positiveEntranceZeroOne P X hX with hbad | hyes
  · rw [hbad] at hgt
    exact (lt_irrefl _ hgt).elim
  · exact hyes

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (alpha rho beta : Real)
    (Pi : Measure Real) (b : Real) (sigma2 : NNReal)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hAlpha : 0 < alpha ∧ alpha < 2)
    (hBeta : -1 < beta ∧ beta < 1)
    (hBetaZeroAtOne : alpha = 1 → beta = 0)
    (hStableSymmetry :
      alpha ≠ 1 →
        rho = 1 / 2 +
          Real.arctan (beta * Real.tan (Real.pi * alpha / 2)) /
            (Real.pi * alpha))
    (hRho : 0 < rho ∧ rho < 1)
    (hStableRange : 0 < alpha * rho ∧ alpha * rho < 1 ∧
      0 < alpha * (1 - rho) ∧ alpha * (1 - rho) < 1)
    (hStableScaling : ∀ t : NNReal, 0 < t →
      ∀ B : Set Real, MeasurableSet B →
      P {omega | X t omega ∈ B} =
        P {omega | ((t : Real) ^ (1 / alpha)) * X 1 omega ∈ B})
    (hPositivity : ∀ t : NNReal, 0 < t →
      P {omega | 0 ≤ X t omega} = ENNReal.ofReal rho)
    (hBothJumps : 0 < Pi (Set.Ioi 0) ∧ 0 < Pi (Set.Iio 0))
    (hExitLawMeasurability : ∀ x : Real,
      Measurable (fun omega =>
        x + X ((firstUpOfOne X x omega).untopD 0) omega - 1) ∧
      Measurable (fun omega =>
        -(x + X ((firstDownOfZero X x omega).untopD 0) omega))) :
    (∀ y : ℝ, 0 ≤ y → P {w | let tau := firstUpOfOne X 1 w
      tau ≠ ⊤ ∧ 1 + X (tau.untopD 0) w ≤ 1 + y} = 1) ∧
    (∀ y : ℝ, 0 ≤ y → P {w | let tau := firstDownOfZero X 0 w
      tau ≠ ⊤ ∧ -(0 + X (tau.untopD 0) w) ≤ y} = 1) := by
  let N := fun t w => -X t w
  have hN : IsRealLevyProcess P N := Kyprianou.Ch07.realLevyProcessNegation P X hX
  have hPos := rbStableStrictPos P X alpha b sigma2 Pi hX hTriplet hBothJumps.1 hStableScaling
  have hUP : P {w | firstEntranceTime X 0 (Ioi 0) w = 0} = 1 :=
    rbEntrance P X hX (P {w | 0 < X 1 w}) (hPos 1 one_pos).2
      (fun t ht => le_of_eq (hPos t ht).1.symm)
  have hNegMass (t : NNReal) (ht : 0 < t) : P {w | 0 < N t w} = 1 - ENNReal.ofReal rho := by
    have hEq : {w | 0 < N t w} = {w | 0 ≤ X t w}ᶜ := by ext w; simp [N]
    rw [hEq, measure_compl (measurableSet_le measurable_const (hX.1 t)) (measure_ne_top _ _),
      measure_univ, hPositivity t ht]
  have hcp : 0 < (1:ENNReal) - ENNReal.ofReal rho :=
    tsub_pos_of_lt (by simpa only [ENNReal.ofReal_one] using
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 1)).mpr hRho.2)
  have hDN := rbEntrance P N hN (1 - ENNReal.ofReal rho) hcp
    (fun t ht => le_of_eq (hNegMass t ht).symm)
  have hUpEq (w : Omega) : firstUpOfOne X 1 w = firstEntranceTime X 0 (Ioi 0) w := by
    unfold firstUpOfOne firstEntranceTime
    congr 2
    ext t
    simp only [mem_setOf_eq, mem_Ioi, zero_add]
    constructor
    · rintro ⟨ht,h⟩; exact ⟨ht,by linarith⟩
    · rintro ⟨ht,h⟩; exact ⟨ht,by linarith⟩
  have hDownEq (w : Omega) : firstDownOfZero X 0 w = firstEntranceTime N 0 (Ioi 0) w := by
    unfold firstDownOfZero firstEntranceTime
    congr 2
    ext t
    simp [N]
  have hAeOfMass (τ : Omega → WithTop NNReal) (hT : AEMeasurable τ P)
      (hMass : P {w | τ w = 0} = 1) : ∀ᵐ w ∂P, τ w = 0 := by
    have hE : {w | τ w = 0} =ᵐ[P] {w | hT.mk τ w = 0} := by
      filter_upwards [hT.ae_eq_mk] with w hw
      change ((τ w = 0) = (hT.mk τ w = 0))
      rw [hw]
    have hM : MeasurableSet {w | hT.mk τ w = 0} := hT.measurable_mk (measurableSet_singleton 0)
    have hm : ∀ᵐ w ∂P, hT.mk τ w = 0 := (mem_ae_iff_prob_eq_one hM).mpr
      ((measure_congr hE).symm.trans hMass)
    filter_upwards [hm,hT.ae_eq_mk] with w ha hb
    exact hb.trans ha
  have hUpAE : ∀ᵐ w ∂P, firstUpOfOne X 1 w = 0 := by
    simp only [hUpEq]
    exact hAeOfMass _ (strictUpperEntranceAEMeasurable P X hX 0) hUP
  have hDownAE : ∀ᵐ w ∂P, firstDownOfZero X 0 w = 0 := by
    simp only [hDownEq]
    exact hAeOfMass _ (strictUpperEntranceAEMeasurable P N hN 0) hDN
  constructor
  · intro y hy
    have hEq : {w | let tau := firstUpOfOne X 1 w
          tau ≠ ⊤ ∧ 1 + X (tau.untopD 0) w ≤ 1 + y} =ᵐ[P] (univ : Set Omega) := by
      filter_upwards [hUpAE,hX.2.1] with w hu hX0
      apply propext
      change (firstUpOfOne X 1 w ≠ ⊤ ∧
        1 + X ((firstUpOfOne X 1 w).untopD 0) w ≤ 1+y) ↔ True
      have hZero : ((0 : WithTop NNReal).untopD 0) = 0 := rfl
      simp [hu,hZero,hX0,hy]
    rw [measure_congr hEq, measure_univ]
  · intro y hy
    have hEq : {w | let tau := firstDownOfZero X 0 w
          tau ≠ ⊤ ∧ -(0 + X (tau.untopD 0) w) ≤ y} =ᵐ[P] (univ : Set Omega) := by
      filter_upwards [hDownAE,hX.2.1] with w hu hX0
      apply propext
      change (firstDownOfZero X 0 w ≠ ⊤ ∧
        -(0 + X ((firstDownOfZero X 0 w).untopD 0) w) ≤ y) ↔ True
      have hZero : ((0 : WithTop NNReal).untopD 0) = 0 := rfl
      simp [hu,hZero,hX0,hy]
    rw [measure_congr hEq, measure_univ]

-- Prove2me | solution 1 for gaussianTwoSidedCreepingForBothRegularLaddersV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T18:43:46.017468+00:00
-- url     : https://prove2.me/submissions/a84539d2-d9d0-486f-ac26-ddf2c7f9f2fd

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic
import Theorems.hex_26.hex_a7.Thm_Kyprianou_Ch06_closedRightHalfPlaneIdentity
import Theorems.hex_3e.hex_34.Thm_Kyprianou_Ch02_subordinatorExponentComplexLaplaceAnalyticV1
import Theorems.hex_00.hex_a4.Thm_complexExponentialSemigroupParameterUniqueV1
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Theorems.hex_bd.hex_73.Thm_canonicalRegularInverseLadderBivariateExponentV1
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_d8.hex_70.Thm_actualLadderHeightHasGenuineKilledStoppedModelV1
import Theorems.hex_cc.hex_af.Thm_killedHeightLaplaceRateTransfersThroughStoppedPathLawV1
import Theorems.hex_a8.hex_6a.Thm_Kyprianou_Ch06_actualKilledHeightComplexLawRealRay
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Theorems.hex_17.hex_06.Thm_killedLadderFourierJumpRateIsSublinearV1
import Theorems.hex_0a.hex_4e.Thm_actualAdmissibleInverseLadderBivariateExponentOnAnySpaceV1
import Theorems.hex_8e.hex_b1.Thm_noncompoundExponentialClockExtensionPreservesLevyAndLocalTimesV1
import Theorems.hex_93.hex_c1.Thm_Kyprianou_Ch06_wienerHopfFactorisationAllFourPartsV2
import Theorems.hex_46.hex_62.Thm_Kyprianou_Ch07_creepingImpliesPositiveAscendingDrift
import Theorems.hex_4f.hex_87.Thm_Kyprianou_Ch07_positiveAscendingDriftImpliesCreeping
import Theorems.hex_91.hex_1d.Thm_Kyprianou_Ch05_killedLaplaceExponentSlopeLimitV1
import Theorems.hex_bb.hex_78.Thm_completedNaturalFiltrationFutureRectanglesV1
import Theorems.hex_31.hex_9c.Thm_Kyprianou_Ch03_completedNaturalCoordinateAdaptedV1
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05 Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem gaussianCoefficientEqualsNormalisedLadderDriftProductV1
    (Ψ U D : ℝ → ℂ) (σ c d e : ℝ) (hc : 0 < c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hwh : ∀ θ : ℝ, (c:ℂ)*Ψ θ = U θ * D θ)
    (hψ : Tendsto (fun θ : ℝ => Ψ θ / ((θ^2 : ℝ) : ℂ)) atTop (𝓝 ((σ / 2 : ℝ) : ℂ)))
    (hU : Tendsto (fun θ : ℝ => U θ / (θ:ℂ)) atTop (𝓝 (-Complex.I*(d:ℂ))))
    (hD : Tendsto (fun θ : ℝ => D θ / (θ:ℂ)) atTop (𝓝 (Complex.I*(e:ℂ)))) :
    c * (σ/2) = d*e ∧ (0 < σ ↔ 0 < d ∧ 0 < e) := by
  have eqfun : (fun θ : ℝ => (c:ℂ)*(Ψ θ / ((θ^2:ℝ):ℂ))) =
      (fun θ : ℝ => (U θ / (θ:ℂ))*(D θ/(θ:ℂ))) := by
    funext θ
    rw [← mul_div_assoc,hwh,div_mul_div_comm,Complex.ofReal_pow,pow_two]
  have h := hψ.const_mul (c:ℂ)
  rw [eqfun] at h
  have eqc := tendsto_nhds_unique h (hU.mul hD)
  have hprod : (-Complex.I*(d:ℂ))*(Complex.I*(e:ℂ)) = ↑(d*e) := by
    push_cast
    calc
      _ = -(Complex.I*Complex.I)*((d:ℂ)*(e:ℂ)) := by ring
      _ = _ := by simp
  rw [hprod] at eqc
  have eq : c * (σ/2) = d*e := by exact_mod_cast eqc
  refine ⟨eq,?_⟩
  constructor
  · intro hσ
    have hm : 0 < d*e := eq ▸ (mul_pos hc (half_pos hσ))
    rcases (mul_pos_iff.mp hm) with ha | ha
    · exact ha
    · exact False.elim ((not_lt_of_ge hd) ha.1)
  · rintro ⟨h₁,h₂⟩
    have hm : 0 < c*(σ/2) := eq.symm ▸ (mul_pos h₁ h₂)
    have hhalf := pos_of_mul_pos_right hm hc.le
    linarith

private theorem genuineLadderExponentExtendsKilledBernsteinTripletToBoundaryV1
    (κ : ℂ → ℂ) (η d : ℝ) (ν : Measure ℝ) (hd : 0 ≤ d)
    (hν : Integrable (fun x : ℝ => min (1:ℝ) |x|) (ν.restrict (Ioi 0)))
    (hκ : DiffContOnCl ℂ κ {z : ℂ | 0 < z.re})
    (hr : ∀ q : ℝ, 0 < q → κ (q:ℂ) = (η:ℂ) +
      ((d:ℂ)*(q:ℂ) + ∫ x in Ioi (0:ℝ), (1-Complex.exp (-(q:ℂ)*(x:ℂ))) ∂ν)) :
    ∀ z : ℂ, 0 ≤ z.re → κ z = (η:ℂ) +
      ((d:ℂ)*z + ∫ x in Ioi (0:ℝ), (1-Complex.exp (-z*(x:ℂ))) ∂ν) := by
  let B (z : ℂ) := (d:ℂ)*z + ∫ x in Ioi (0:ℝ), (1-Complex.exp (-z*(x:ℂ))) ∂ν
  intro z hz
  have heq : κ z - (η:ℂ) = B z := by
    apply complexExponentialSemigroupParameterUniqueV1
    intro t ht
    let a : ℂ := -(t:ℂ)
    have hcos : DiffContOnCl ℂ (fun w => Complex.exp (a*(κ w - (η:ℂ)))) {w : ℂ | 0 < w.re} :=
      ⟨((differentiableOn_const a).mul (hκ.1.sub (differentiableOn_const (η:ℂ)))).cexp,
       (continuousOn_const.mul (hκ.2.sub continuousOn_const)).cexp⟩
    have hB : DiffContOnCl ℂ (fun w => Complex.exp (a*B w)) {w : ℂ | 0 < w.re} := by
      have h := (Kyprianou.Ch02.subordinatorExponentComplexLaplaceAnalyticV1 ν hν d hd t.toNNReal).1
      simpa only [a,B,Real.coe_toNNReal t ht] using h
    apply Kyprianou.Ch06.closedRightHalfPlaneIdentity _ _ hcos hB _ z hz
    intro q hq
    change Complex.exp (a*(κ (q:ℂ)-(η:ℂ))) = Complex.exp (a*B (q:ℂ))
    rw [hr q hq]
    simp only [B,add_sub_cancel_left]
  change κ z = (η:ℂ) + B z
  linear_combination heq

private theorem simultaneousRegularAdmissibleLaddersOnCompletedNaturalFiltrationV1
    {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
    (hU : IsRegularFor P X 0 (Ici 0))
    (hD : IsRegularFor P (fun t w => -X t w) 0 (Ici 0)) :
    ∃ (F : Filtration NNReal m) (L D : NNReal → Ω → NNReal),
      Kyprianou.Ch03.IsCompletedNaturalFiltration P (fun t w => if t=0 then 0 else X t w) F ∧
      IsAdmissibleLocalTimeAtMaximum P (fun t => F t) X L ∧
      IsAdmissibleLocalTimeAtMaximum P (fun t => F t) (fun t w => -X t w) D := by
  have hn := Kyprianou.Ch07.realLevyProcessNegation P X hX
  obtain ⟨F,L,_,hF,hL,_⟩ := canonicalRegularInverseLadderBivariateExponentV1 P X hX hU
  obtain ⟨G,D,_,hG,hD',_⟩ := canonicalRegularInverseLadderBivariateExponentV1 P _ hn hD
  have neg_le (f : Ω → ℝ) :
      MeasurableSpace.comap (fun w => -f w) inferInstance ≤ MeasurableSpace.comap f inferInstance := by
    have h : @Measurable Ω ℝ (MeasurableSpace.comap f inferInstance) inferInstance f :=
      measurable_iff_comap_le.mpr le_rfl
    exact h.neg.comap_le
  have neg_eq (f : Ω → ℝ) :
      MeasurableSpace.comap (fun w => -f w) inferInstance = MeasurableSpace.comap f inferInstance :=
    le_antisymm (neg_le _) (by simpa only [neg_neg] using neg_le (fun w => -f w))
  have he (t : NNReal) : F t = G t := by
    rw [hF,hG]
    congr 1
    unfold PerfCorrMSQ.natFiltr
    apply iSup_congr
    intro u
    apply iSup_congr
    intro _
    by_cases hu : u = 0
    · simp [hu]
    · simpa only [hu, ↓reduceIte] using (neg_eq (X u)).symm
  exact ⟨F,L,D,hF,hL,by simpa only [he] using hD'⟩

private theorem realRayLadderBernsteinTripletExistsForCompatibleClockV1
    {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (F : NNReal → MeasurableSpace Ω) (L : NNReal → Ω → NNReal)
    (κ : ℂ → ℂ → ℂ)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hC : ∀ (t : NNReal) (A : Set Ω), P A = 0 → MeasurableSet[F t] A)
    (hA : ∀ t : NNReal, Measurable[F t] (X t))
    (hI : ∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal) (A : Fin k → Set ℝ) (B : Set Ω),
      (∀ i, MeasurableSet (A i)) → MeasurableSet[F s] B →
      P {w | w ∈ B ∧ ∀ i, X (s + times i) w - X s w ∈ A i} =
        P B * P {w | ∀ i, X (times i) w ∈ A i})
    (hκ : ∀ a b : ℂ, 0 ≤ a.re → 0 ≤ b.re → ∀ t : NNReal,
      (∫ w, let tau := inverseLocalTime L t w
        if tau = ⊤ then (0:ℂ) else Complex.exp
          (-a * (↑((tau.untopD 0 : NNReal) : ℝ) : ℂ) -
            b * (↑(runningMaximum X (tau.untopD 0) w) : ℂ)) ∂P) =
      Complex.exp (-((t : ℝ) : ℂ) * κ a b)) :
    ∃ (η d : ℝ) (Pi : Measure ℝ) (Φ : ℝ → ℝ),
      IsKilledLaplaceTriplet η d Pi Φ ∧
      ∀ q : ℝ, 0 ≤ q → κ 0 (q:ℂ) = ((Φ q):ℂ) := by
  classical
  let Y (t : NNReal) (w : Ω) := runningMaximum X ((inverseLocalTime L t w).untopD 0) w
  let H (t : NNReal) (w : Ω) := (Y t w).toNNReal
  let D (w : Ω) := sSup ((fun t : NNReal => (L t w : WithTop NNReal)) '' univ)
  let W := WithTop NNReal × (NNReal → WithTop NNReal)
  let K (w : Ω) : W := (D w,fun t => if (t : WithTop NNReal) < D w then (H t w : WithTop NNReal) else ⊤)
  obtain ⟨hKm,Ω',m',Q,hQ,G,E,η,d,Pi,Φ,hKilled,hTrip,hLap,hZero,hRight,hK'm,hLaw⟩ :=
    actualLadderHeightHasGenuineKilledStoppedModelV1 P X F L hX hL hC hA hI
  letI : MeasurableSpace Ω' := m'
  letI : IsProbabilityMeasure Q := hQ
  let K' (w : Ω') : W := (E w,fun t => if (t : WithTop NNReal) < E w then (G t w : WithTop NNReal) else ⊤)
  change Measurable K at hKm
  change Measurable K' at hK'm
  change P.map K = Q.map K' at hLaw
  have hFin (r : NNReal) (w : Ω) : (r : WithTop NNReal) < D w ↔ inverseLocalTime L r w ≠ ⊤ := by
    constructor
    · intro hr
      obtain ⟨_,⟨u,_,rfl⟩,hu⟩ := lt_sSup_iff.mp hr
      exact ne_top_of_le_ne_top WithTop.coe_ne_top (sInf_le (show (u : WithTop NNReal) ∈
        ((fun t : NNReal => (t : WithTop NNReal)) '' {t | r < L t w}) from ⟨u,WithTop.coe_lt_coe.mp hu,rfl⟩))
    · intro h
      obtain ⟨_,⟨u,hu,rfl⟩,_⟩ := sInf_lt_iff.mp (lt_top_iff_ne_top.mpr h)
      exact (WithTop.coe_lt_coe.mpr hu).trans_le (le_sSup ⟨u,mem_univ _,rfl⟩)
  have hHY : ∀ᵐ w ∂P, ∀ t, (H t w : ℝ) = Y t w := by
    filter_upwards [hX.2.1,hX.2.2.2.2] with w h0 hPath t
    let v := (inverseLocalTime L t w).untopD 0
    obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
      (fun r => X r w) (fun r => (hPath r).1)
      (fun r => by
        rcases (hPath r).2 with hr | hr
        · subst r; exact ⟨X 0 w,by simp⟩
        · exact hr) v
    have hB : BddAbove ((fun u => X u w) '' Icc 0 v) :=
      ⟨b,fun y ⟨u,hu,e⟩ => e ▸ hb ⟨⟨u,hu⟩,rfl⟩⟩
    apply Real.coe_toNNReal
    rw [← h0]
    exact le_csSup hB ⟨0,⟨le_rfl,bot_le⟩,rfl⟩
  have hActRate (q : ℝ) (hq : 0 ≤ q) :
      (∫ w, if ((1 : NNReal) : WithTop NNReal) < D w then Real.exp (-q*(H 1 w : ℝ)) else 0 ∂P) =
      Real.exp (-(κ 0 (q:ℂ)).re) := by
    have h := actualKilledHeightComplexLawRealRay P X L (κ 0) (by
      intro t b hb
      simpa using hκ 0 b (by simp) hb t)
    apply Eq.trans _ (by simpa using (h q hq).2 1)
    apply integral_congr_ae
    filter_upwards [hHY] with w hw
    by_cases hd : ((1 : NNReal) : WithTop NNReal) < D w
    · have ht := (hFin 1 w).mp hd
      simp only [hd,if_true,ht,if_false,hw,Y,neg_mul]
    · have ht : inverseLocalTime L 1 w = ⊤ := not_not.mp (fun e => hd ((hFin 1 w).mpr e))
      simp only [hd,if_false,ht,if_true]
  have hEq := killedHeightLaplaceRateTransfersThroughStoppedPathLawV1 P Q H G D E η d Pi Φ
    (fun q => (κ 0 (q : ℂ)).re) hKilled hTrip hLap hActRate hKm hK'm hLaw
  refine ⟨η,d,Pi,Φ,hTrip,?_⟩
  intro q hq
  have hReal := actualKilledHeightComplexLawRealRay P X L (κ 0) (by
    intro t b hb
    simpa using hκ 0 b (by simp) hb t)
  rw [(hReal q hq).1,hEq q hq]

private theorem ladderBernsteinSpatialFourierSlopesV1
    (κ : ℂ → ℂ) (η d : ℝ) (ν : Measure ℝ)
    (hν : Integrable (fun x : ℝ => min (1:ℝ) |x|) (ν.restrict (Ioi 0)))
    (hκ : ∀ z : ℂ, 0 ≤ z.re → κ z = (η:ℂ) +
      ((d:ℂ)*z + ∫ x in Ioi (0:ℝ), (1-Complex.exp (-z*(x:ℂ))) ∂ν)) :
    Tendsto (fun θ : ℝ => κ (-Complex.I*(θ:ℂ)) / (θ:ℂ)) atTop
      (𝓝 (-Complex.I*(d:ℂ))) ∧
    Tendsto (fun θ : ℝ => κ (Complex.I*(θ:ℂ)) / (θ:ℂ)) atTop
      (𝓝 (Complex.I*(d:ℂ))) := by
  let J (θ : ℝ) := ∫ x in Ioi (0:ℝ), (1-Complex.exp (Complex.I*((θ*x:ℝ):ℂ))) ∂ν
  let l := comap (fun θ : ℝ => |θ|) atTop
  have hw : Tendsto (fun θ : ℝ => |θ|) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun x hx => hx.trans (le_abs_self x)⟩
  have hpos : Tendsto (fun θ : ℝ => θ) atTop l :=
    tendsto_comap_iff.mpr hw
  have hneg : Tendsto (fun θ : ℝ => -θ) atTop l :=
    tendsto_comap_iff.mpr (by simpa only [Function.comp_def,abs_neg] using hw)
  have hJ := killedLadderFourierJumpRateIsSublinearV1 (ν.restrict (Ioi 0)) hν
  change Tendsto (fun θ => J θ / (θ:ℂ)) l (𝓝 0) at hJ
  have hJu : Tendsto (fun θ : ℝ => J θ / (θ:ℂ)) atTop (𝓝 0) := hJ.comp hpos
  have hJd : Tendsto (fun θ : ℝ => J (-θ) / (θ:ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Complex.ofReal_neg,div_neg,neg_neg,neg_zero] using (hJ.comp hneg).neg
  have hInv : Tendsto (fun θ : ℝ => (θ:ℂ)⁻¹) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    simpa only [norm_inv,Complex.norm_real,Real.norm_eq_abs,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hw)
  have hη := hInv.const_mul (η:ℂ)
  constructor
  · have h := (hη.add (tendsto_const_nhds (x := -Complex.I*(d:ℂ)))).add hJu
    simp only [mul_zero,zero_add,add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with θ ht
    have hθ : (θ:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    rw [hκ _ (by simp [Complex.mul_re])]
    have e : (∫ x in Ioi (0:ℝ), (1-Complex.exp (-(-Complex.I*(θ:ℂ))*(x:ℂ))) ∂ν)
        = J θ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      push_cast
      congr 2
      ring
    rw [e]
    field_simp [hθ]
    ring
  · have h := (hη.add (tendsto_const_nhds (x := Complex.I*(d:ℂ)))).add hJd
    simp only [mul_zero,zero_add,add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with θ ht
    have hθ : (θ:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    rw [hκ _ (by simp [Complex.mul_re])]
    have e : (∫ x in Ioi (0:ℝ), (1-Complex.exp (-(Complex.I*(θ:ℂ))*(x:ℂ))) ∂ν)
        = J (-θ) := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      push_cast
      congr 2
      ring
    rw [e]
    field_simp [hθ]
    ring

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Ω → ℝ) (ψ : ℝ → ℂ) (σ : NNReal)
    (hX : IsRealLevyProcess P X) (hNC : ¬ IsCompoundPoissonProcess P X)
    (hNd : ¬ IsCompoundPoissonProcess P (fun t w => -X t w))
    (hU : IsRegularFor P X 0 (Ici 0))
    (hD : IsRegularFor P (fun t w => -X t w) 0 (Ici 0))
    (hψ : ∀ (t : NNReal) (θ : ℝ),
      (∫ w, Complex.exp (Complex.I * ((θ*X t w : ℝ) : ℂ)) ∂P) =
        Complex.exp (-((t:ℝ):ℂ)*ψ θ))
    (hLim : Tendsto (fun θ : ℝ => ψ θ / ((θ^2:ℝ):ℂ)) atTop (𝓝 (((σ:ℝ)/2:ℝ):ℂ))) :
    ((0 < creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) 1 ∧
      0 < creepingProbability P (fun t w => -X t w) (fun _ => (⊤ : WithTop NNReal)) 1) ↔
      0 < σ) := by
  classical
  let Y (t : NNReal) (w : Ω) := -X t w
  have hY : IsRealLevyProcess P Y := Kyprianou.Ch07.realLevyProcessNegation P X hX
  obtain ⟨G,L,D,hNat,hL,hD'⟩ :=
    simultaneousRegularAdmissibleLaddersOnCompletedNaturalFiltrationV1 P X hX hU hD
  let F (t : NNReal) : MeasurableSpace Ω := G t
  have hC (t : NNReal) (A : Set Ω) (hA : P A = 0) : MeasurableSet[F t] A := by
    change MeasurableSet[G t] A
    obtain ⟨N,hAN,hNm,hN⟩ := exists_measurable_superset_of_null hA
    rw [hNat t]
    exact (le_sup_right : MeasurableSpace.generateFrom
      {B : Set Ω | ∃ N : Set Ω, MeasurableSet N ∧ P N = 0 ∧ B ⊆ N} ≤ _) A
      (MeasurableSpace.measurableSet_generateFrom ⟨N,hNm,hN,hAN⟩)
  have hA (t : NNReal) : Measurable[F t] (X t) := by
    have h := Kyprianou.Ch03.completedNaturalCoordinateAdaptedV1 P
      (fun t w => if t = 0 then 0 else X t w) G hNat t
    by_cases ht : t = 0
    · subst t
      intro A hA
      by_cases hz : (0 : Real) ∈ A
      · have hn : P (X 0 ⁻¹' A)ᶜ = 0 := by
          rw [← measure_empty (μ := P)]
          apply measure_congr
          filter_upwards [hX.2.1] with w hw
          apply propext
          change (¬ X 0 w ∈ A) ↔ False
          simp [hw,hz]
        simpa only [compl_compl] using (hC 0 _ hn).compl
      · apply hC 0
        rw [← measure_empty (μ := P)]
        apply measure_congr
        filter_upwards [hX.2.1] with w hw
        apply propext
        change X 0 w ∈ A ↔ False
        simp [hw,hz]
    · simpa [F,ht] using h
  have hI := completedNaturalFiltrationFutureRectanglesV1 P G X hX hNat
  have hIA (s : NNReal) (n : Nat) (times : Fin n → NNReal)
      (A : Fin n → Set ℝ) (B : Set Ω) (hAm : ∀ i, MeasurableSet (A i)) (hBm : MeasurableSet[F s] B) :
      P {w | w ∈ B ∧ ∀ i, Y (s+times i) w - Y s w ∈ A i} =
      P B * P {w | ∀ i, Y (times i) w ∈ A i} := by
    let A' (i : Fin n) := (fun x : ℝ => -x) ⁻¹' A i
    have hh := hI s n times A' B (fun i => measurable_neg (hAm i)) hBm
    simpa only [Y,A',Set.mem_preimage,neg_sub,neg_sub_neg] using hh
  obtain ⟨κ,hκ,hCont,hDiff⟩ := actualAdmissibleInverseLadderBivariateExponentOnAnySpaceV1 P F X L hX hL
  obtain ⟨K,hK,hCont',hDiff'⟩ := actualAdmissibleInverseLadderBivariateExponentOnAnySpaceV1 P F Y D hY hD'
  have hκ' (a b : ℂ) (ha : 0 ≤ a.re) (hb : 0 ≤ b.re) (r : NNReal) :
      (∫ w, let tau := inverseLocalTime L r w
        if tau = ⊤ then (0:ℂ) else Complex.exp
          (-a * (↑((tau.untopD 0 : NNReal) : ℝ) : ℂ) -
            b * (↑(runningMaximum X (tau.untopD 0) w) : ℂ)) ∂P) =
      Complex.exp (-((r : ℝ) : ℂ) * κ a b) := by
    simpa only [neg_add,neg_mul,sub_eq_add_neg] using hκ a b ha hb r
  have hK' (a b : ℂ) (ha : 0 ≤ a.re) (hb : 0 ≤ b.re) (r : NNReal) :
      (∫ w, let tau := inverseLocalTime D r w
        if tau = ⊤ then (0:ℂ) else Complex.exp
          (-a * (↑((tau.untopD 0 : NNReal) : ℝ) : ℂ) -
            b * (↑(runningMaximum Y (tau.untopD 0) w) : ℂ)) ∂P) =
      Complex.exp (-((r : ℝ) : ℂ) * K a b) := by
    simpa only [neg_add,neg_mul,sub_eq_add_neg] using hK a b ha hb r
  obtain ⟨η,d,ν,Φ,htr,hΦ⟩ := realRayLadderBernsteinTripletExistsForCompatibleClockV1
    P X F L κ hX hL hC hA hI hκ'
  obtain ⟨η',d',ν',Φ',htr',hΦ'⟩ := realRayLadderBernsteinTripletExistsForCompatibleClockV1
    P Y F D K hY hD' hC (fun t => (hA t).neg) hIA hK'
  have boundary (f : ℂ → ℂ → ℂ) (j e : ℝ) (v : Measure ℝ) (φ : ℝ → ℝ)
      (hf : ContinuousOn (fun p : ℂ × ℂ => f p.1 p.2) {p | 0 ≤ p.1.re ∧ 0 ≤ p.2.re})
      (hD : ∀ a : ℂ, 0 ≤ a.re → DifferentiableOn ℂ (f a) {z : ℂ | 0 < z.re})
      (hT : IsKilledLaplaceTriplet j e v φ) (hR : ∀ q : ℝ, 0 ≤ q → f 0 (q:ℂ) = (φ q:ℂ)) :
      ∀ z : ℂ, 0 ≤ z.re → f 0 z = (j:ℂ) +
        ((e:ℂ)*z + ∫ x in Ioi (0:ℝ), (1-Complex.exp (-z*(x:ℂ))) ∂v) := by
    have hInt : Integrable (fun x : ℝ => min (1:ℝ) |x|) (v.restrict (Ioi 0)) :=
      by
        refine ⟨(show Measurable fun x : ℝ => min 1 |x| by fun_prop).aestronglyMeasurable,
          (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => le_min zero_le_one (abs_nonneg x))).mpr ?_⟩
        convert hT.2.2.2.1 using 1
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (μ := v) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with x hx
        rw [abs_of_nonneg (le_of_lt hx)]
    have hCons : ContinuousOn (f 0) {z : ℂ | 0 ≤ z.re} :=
      hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun z hz => ⟨by simp,hz⟩)
    have hClose : closure {z : ℂ | 0 < z.re} ⊆ {z : ℂ | 0 ≤ z.re} :=
      closure_minimal (fun z hz => (show 0 < z.re from hz).le) (isClosed_le continuous_const Complex.continuous_re)
    refine genuineLadderExponentExtendsKilledBernsteinTripletToBoundaryV1 (f 0) j e v hT.2.1 hInt
      ⟨hD 0 (by simp),hCons.mono hClose⟩ ?_
    intro q hq
    rw [hR q hq.le,hT.2.2.2.2 q hq.le]
    push_cast
    have heq : (∫ x in Ioi (0:ℝ), (1-Complex.exp (-(q:ℂ)*(x:ℂ))) ∂v) =
        ((∫ x in Ioi (0:ℝ), (1-Real.exp (-q*x)) ∂v : ℝ):ℂ) := by
      rw [← integral_complex_ofReal]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      change (1:ℂ)-Complex.exp (-(q:ℂ)*(x:ℂ)) = ((1-Real.exp (-q*x):ℝ):ℂ)
      have hE : ((Real.exp (-q*x):ℝ):ℂ) = Complex.exp (-(q:ℂ)*(x:ℂ)) := by
        rw [Complex.ofReal_exp]
        push_cast
        rfl
      rw [Complex.ofReal_sub,Complex.ofReal_one,hE]
    rw [heq]
    ring
  have hBU := boundary κ η d ν Φ hCont hDiff htr hΦ
  have hBD := boundary K η' d' ν' Φ' hCont' hDiff' htr' hΦ'
  have hInt (v : Measure ℝ) (j e : ℝ) (φ : ℝ → ℝ) (hT : IsKilledLaplaceTriplet j e v φ) :
      Integrable (fun x : ℝ => min (1:ℝ) |x|) (v.restrict (Ioi 0)) :=
    by
      refine ⟨(show Measurable fun x : ℝ => min 1 |x| by fun_prop).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => le_min zero_le_one (abs_nonneg x))).mpr ?_⟩
      convert hT.2.2.2.1 using 1
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := v) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with x hx
      rw [abs_of_nonneg (le_of_lt hx)]
  have hSU := (ladderBernsteinSpatialFourierSlopesV1 (κ 0) η d ν (hInt ν η d Φ htr) hBU).1
  have hSD := (ladderBernsteinSpatialFourierSlopesV1 (K 0) η' d' ν' (hInt ν' η' d' Φ' htr') hBD).2
  obtain ⟨mu,hmu,hXq,hNCq,hLq,hDq,hLaw,hInd,hIntq,_⟩ :=
    noncompoundExponentialClockExtensionPreservesLevyAndLocalTimesV1 P 1 zero_lt_one F X L D hX hNC hL hD'
  letI : IsProbabilityMeasure mu := hmu
  let Q := P.prod mu
  let Xq (t : NNReal) (z : Ω × NNReal) := X t z.1
  let Fq (t : NNReal) := (F t).comap (Prod.fst : Ω × NNReal → Ω)
  let Lq (t : NNReal) (z : Ω × NNReal) := L t z.1
  let Dq (t : NNReal) (z : Ω × NNReal) := D t z.1
  have hψq (t : NNReal) (θ : ℝ) :
      (∫ z, Complex.exp (Complex.I*((θ*Xq t z:ℝ):ℂ)) ∂Q) =
        Complex.exp (-((t:ℝ):ℂ)*ψ θ) :=
    (hIntq _).trans (hψ t θ)
  have hκq (a b : ℂ) (ha : 0 ≤ a.re) (hb : 0 ≤ b.re) (r : NNReal) :
      (∫ z, let tau := inverseLocalTime Lq r z
        if tau = ⊤ then (0:ℂ) else Complex.exp
          (-a * (↑((tau.untopD 0 : NNReal) : ℝ) : ℂ) -
            b * (↑(runningMaximum Xq (tau.untopD 0) z) : ℂ)) ∂Q) =
      Complex.exp (-((r : ℝ) : ℂ) * κ a b) :=
    (hIntq _).trans (hκ' a b ha hb r)
  have hKq (a b : ℂ) (ha : 0 ≤ a.re) (hb : 0 ≤ b.re) (r : NNReal) :
      (∫ z, let tau := inverseLocalTime Dq r z
        if tau = ⊤ then (0:ℂ) else Complex.exp
          (-a * (↑((tau.untopD 0 : NNReal) : ℝ) : ℂ) -
            b * (↑(runningMaximum (fun t v => -Xq t v) (tau.untopD 0) z) : ℂ)) ∂Q) =
      Complex.exp (-((r : ℝ) : ℂ) * K a b) :=
    (hIntq _).trans (hK' a b ha hb r)
  have hWH := Kyprianou.Ch06.wienerHopfFactorisationAllFourPartsV2 Q Xq Fq Lq Dq Prod.snd 1 ψ κ K
    zero_lt_one hXq hNCq hLq hDq measurable_snd hLaw hInd hψq hκq hKq
    (fun a ha => hDiff a ha.le) (fun a ha => hDiff' a ha.le) hCont hCont'
  obtain ⟨c,e,hc,he,_,_,_,hWHprod⟩ := hWH.2.2.2.2.2.2.2
  have hσ := (gaussianCoefficientEqualsNormalisedLadderDriftProductV1 ψ
    (fun θ => κ 0 (-Complex.I*(θ:ℂ))) (fun θ => K 0 (Complex.I*(θ:ℂ))) σ
    (c*e) d d' (mul_pos hc he) htr.2.1 htr'.2.1 hWHprod hLim hSU hSD).2
  have hSlope (f : ℂ → ℂ) (j e : ℝ) (v : Measure ℝ) (φ : ℝ → ℝ)
      (hT : IsKilledLaplaceTriplet j e v φ)
      (hf : ∀ q : ℝ, 0 ≤ q → f (q:ℂ) = (φ q:ℂ)) :
      Tendsto (fun q : ℝ => (f (q:ℂ)).re/q) atTop (𝓝 e) := by
    apply (killedLaplaceExponentSlopeLimitV1 j e v φ hT).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with q hq
    simp [hf q hq]
  have iffU : (0 < creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) 1 ↔ 0 < d) := by
    constructor
    · intro h
      obtain ⟨d₀,hd₀,hlim⟩ := Kyprianou.Ch07.creepingImpliesPositiveAscendingDrift
        P X F L κ hX hNC hL hκ' 1 zero_lt_one h
      simpa only [tendsto_nhds_unique hlim (hSlope (κ 0) η d ν Φ htr hΦ)] using hd₀
    · intro h
      exact Kyprianou.Ch07.positiveAscendingDriftImpliesCreeping
        P X F L κ hX hNC hL hκ' 1 zero_lt_one ⟨d,h,hSlope (κ 0) η d ν Φ htr hΦ⟩
  have iffD : (0 < creepingProbability P Y (fun _ => (⊤ : WithTop NNReal)) 1 ↔ 0 < d') := by
    constructor
    · intro h
      obtain ⟨d₀,hd₀,hlim⟩ := Kyprianou.Ch07.creepingImpliesPositiveAscendingDrift
        P Y F D K hY hNd hD' hK' 1 zero_lt_one h
      simpa only [tendsto_nhds_unique hlim (hSlope (K 0) η' d' ν' Φ' htr' hΦ')] using hd₀
    · intro h
      exact Kyprianou.Ch07.positiveAscendingDriftImpliesCreeping
        P Y F D K hY hNd hD' hK' 1 zero_lt_one ⟨d',h,hSlope (K 0) η' d' ν' Φ' htr' hΦ'⟩
  change (_ ∧ 0 < creepingProbability P Y _ 1) ↔ _
  rw [iffU,iffD]
  exact (NNReal.coe_pos.trans hσ).symm

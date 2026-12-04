-- Prove2me | solution 1 for ascendingHeightOwnKernelForIncreasingCaseV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T18:24:20.913504+00:00
-- url     : https://prove2.me/submissions/8c279fe6-c516-43e3-92d3-bc9a98f4fe62

import Theorems.hex_55.hex_a2.Thm_noncompoundCharacteristicExponentNotZeroV1
import Theorems.hex_5b.hex_b3.Thm_Kyprianou_Ch05_nonzeroUnkilledLaplaceExponentPositiveV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Theorems.hex_a5.hex_38.Thm_killedSubordinatorPositiveOvershootTailRenewalKernelV1
import Theorems.hex_7e.hex_17.Thm_Kyprianou_Ch05_killedPotential_laplaceTransform
import Theorems.hex_d6.hex_55.Thm_Kyprianou_Ch05_measureEqOfFinitePositiveLaplace
import Theorems.hex_46.hex_de.Thm_Kyprianou_Ch05_canonicalKilledPotentialFamilyV1
import Theorems.hex_ea.hex_6a.Thm_Kyprianou_Ch06_Bridges_subordinatorToPublished
import Theorems.hex_00.hex_a4.Thm_complexExponentialSemigroupParameterUniqueV1
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Theorems.hex_dc.hex_86.Thm_AvramDividend_Classical_positiveLIntegral_exp_neg_mul_Ioi
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false
open MeasureTheory Set Filter Kyprianou.Ch05
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem scaleUnkilledLaplaceTripletByPositiveRateV1
    (d c : ℝ) (ν : Measure ℝ) (φ : ℝ → ℝ)
    (hT : IsKilledLaplaceTriplet 0 d ν φ) (hc : 0 < c) :
    IsKilledLaplaceTriplet 0 (c*d) (ENNReal.ofReal c • ν) (fun b => c*φ b) := by
  rcases hT with ⟨_,hd,hs,hI,hφ⟩
  refine ⟨le_rfl,mul_nonneg hc.le hd,?_,?_,?_⟩
  · rw [Measure.smul_apply,hs,smul_zero]
  · rw [Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI
  · intro b hb
    dsimp only
    rw [hφ b hb,Measure.restrict_smul,integral_smul_measure]
    simp only [ENNReal.toReal_ofReal hc.le,smul_eq_mul,zero_add]
    ring

private theorem unkilledSubordinatorHasInfiniteLifetimeV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : NNReal → Ω → ℝ) (hY : Kyprianou.Ch03.IsSubordinator P Y) :
    Kyprianou.Ch05.IsKilledSubordinator P Y (fun _ => (⊤ : WithTop NNReal)) 0 := by
  refine ⟨hY,le_rfl,measurable_const,fun _ _ => rfl,?_,?_⟩
  · intro t
    change P {w : Ω | (t : WithTop NNReal) < ⊤} = _
    rw [show {w : Ω | (t : WithTop NNReal) < ⊤} = univ from Set.eq_univ_of_forall (fun _ => WithTop.coe_lt_top _)]
    simp
  · rw [MeasurableSpace.comap_const]
    exact ProbabilityTheory.indep_bot_left _

private theorem pureOriginalKernelFromScaledHeightExponentV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (hX : Kyprianou.Ch06.IsSubordinatorProcess P X)
    (Z : NNReal → Ω → ℝ) (hZ : Kyprianou.Ch03.IsSubordinator P Z)
    (hEq : ∀ᵐ w ∂P, ∀ t, Z t w = X t w)
    (d c : ℝ) (ν U : Measure ℝ) (φ : ℝ → ℝ)
    (hT : Kyprianou.Ch05.IsKilledLaplaceTriplet 0 d ν φ) (hc : 0 < c)
    (hpos : ∀ b, 0 < b → 0 < φ b)
    (hScalar : ∀ t : NNReal, ∀ b : ℝ, 0 ≤ b →
      (∫ w, Real.exp (-b*X t w) ∂P) = Real.exp (-(t:ℝ)*(c*φ b)))
    (hU : ∀ b : ℝ, 0 < b →
      (∫⁻ h, ENNReal.ofReal (Real.exp (-b*h)) ∂U) = (ENNReal.ofReal (φ b))⁻¹)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (Zleft : NNReal → Ω → ℝ) (hLeft : IsLeftLimitVersion P Z Zleft) :
    (let D : Ω → WithTop NNReal := fun _ => ⊤
     P {w | PassageFinite X D x w ∧ y < passageOvershoot X D x w}) =
      ∫⁻ h in Icc 0 x, ν (Ioi (y+x-h)) ∂U := by
  classical
  let D : Ω → WithTop NNReal := fun _ => ⊤
  have hK : IsKilledSubordinator P Z D 0 := unkilledSubordinatorHasInfiniteLifetimeV1 P Z hZ
  obtain ⟨V,hV⟩ := canonicalKilledPotentialFamilyV1 P Z D 0 hK
  have hTc := scaleUnkilledLaplaceTripletByPositiveRateV1 d c ν φ hT hc
  let f (b : ℝ) := c*φ b
  have hZLaw (t : NNReal) (b : ℝ) (hb : 0 ≤ b) :
      (∫ w, Real.exp (-b*Z t w) ∂P) = Real.exp (-(t:ℝ)*(f b-0)) := by
    rw [sub_zero,← hScalar t b hb]
    apply integral_congr_ae
    filter_upwards [hEq] with w hw
    rw [hw t]
  have hUV : U = ENNReal.ofReal c • V 0 := by
    apply measureEqOfFinitePositiveLaplace
    · intro b hb
      rw [hU b hb]
      exact ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (hpos b hb))
    · intro b hb
      rw [hU b hb,lintegral_smul_measure,
        killedPotential_laplaceTransform P Z D 0 (c*d) _ f hK hTc hZLaw V hV 0 le_rfl b hb.le,zero_add,smul_eq_mul]
      dsimp only [f]
      rw [← ENNReal.ofReal_inv_of_pos (hpos b hb),← ENNReal.ofReal_inv_of_pos (mul_pos hc (hpos b hb)),
        ← ENNReal.ofReal_mul hc.le]
      congr 1
      field_simp [hc.ne',(hpos b hb).ne']
  have hEvent : P {w | PassageFinite X D x w ∧ y < passageOvershoot X D x w} =
        P {w | PassageFinite Z D x w ∧ y < passageOvershoot Z D x w} := by
    apply measure_congr
    filter_upwards [hEq] with w hw
    change (PassageFinite X D x w ∧ y < passageOvershoot X D x w) =
           (PassageFinite Z D x w ∧ y < passageOvershoot Z D x w)
    have he : strictUpcrossing Z D x w = strictUpcrossing X D x w := by
      simp only [strictUpcrossing,hw]
    simp only [PassageFinite,passageOvershoot,passageFiniteTime,he,hw]
  change P {w | PassageFinite X D x w ∧ y < passageOvershoot X D x w} = _
  rw [hEvent,killedSubordinatorPositiveOvershootTailRenewalKernelV1 P Z Zleft D 0 (c*d)
    (ENNReal.ofReal c • ν) f hK hTc hZLaw hLeft V hV x y hx hy,hUV,
    Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul]
  have hm : Measurable (fun h : ℝ => ν (Ioi (y+x-h))) := by
    apply Monotone.measurable
    intro a b hab
    exact measure_mono (Ioi_subset_Ioi (by linarith))
  simp_rw [Measure.smul_apply,smul_eq_mul]
  rw [lintegral_const_mul _ hm]
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem pureAscendingScaledMarginalLaplaceFromBoundaryV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X H : NNReal → Ω → ℝ) (D : NNReal → Ω → WithTop NNReal)
    (hXm : ∀ t, Measurable (X t)) (φ : ℝ → ℝ) (k ψ : ℝ → ℂ) (c : ℝ) (hc : 0 < c)
    (hk0 : k 0 = 0) (hk : ∀ ξ, (c:ℂ)*k ξ = ψ ξ)
    (hX : ∀ (t : NNReal) (ξ : ℝ),
      (∫ w, Complex.exp (Complex.I * (↑(ξ*X t w) : ℂ)) ∂P) =
        Complex.exp (-(↑(t:ℝ):ℂ)*ψ ξ))
    (hH : ∀ (r : NNReal) (ξ : ℝ),
      (∫ w, if D r w = ⊤ then 0 else Complex.exp (Complex.I*(ξ:ℂ)*(H r w:ℂ)) ∂P) =
        Complex.exp (-(↑(r:ℝ):ℂ)*k ξ))
    (hLap : ∀ (r : NNReal) (b : ℝ), 0 ≤ b →
      (∫ w, if D r w = ⊤ then 0 else Real.exp (-b*H r w) ∂P) = Real.exp (-(r:ℝ)*φ b)) :
    (∀ r : NNReal, ∀ᵐ w ∂P, D r w ≠ ⊤) ∧
      ∀ (t : NNReal) (b : ℝ), 0 ≤ b →
        (∫ w, Real.exp (-b*X t w) ∂P) = Real.exp (-(t:ℝ)*(c*φ b)) := by
  classical
  have hAlive (r : NNReal) : ∀ᵐ w ∂P, D r w ≠ ⊤ := by
    let f (w : Ω) : ℝ := if D r w = ⊤ then 0 else 1
    have h0 := hH r 0
    have he : (∫ w, (f w : ℂ) ∂P) =
        ∫ w, (if D r w = ⊤ then 0 else Complex.exp (Complex.I*((0:ℝ):ℂ)*(H r w:ℂ))) ∂P := by
      apply integral_congr_ae
      filter_upwards with w
      by_cases hw : D r w = ⊤ <;> simp [f,hw]
    rw [← he,integral_complex_ofReal,hk0] at h0
    have hReal : ∫ w, f w ∂P = 1 := by
      apply Complex.ofReal_injective
      simpa using h0
    have hi : Integrable f P := by
      by_contra h
      rw [integral_undef h] at hReal
      norm_num at hReal
    have hDiff : (∫ w, 1 - f w ∂P) = 0 := by
      rw [integral_sub (integrable_const _) hi,hReal,integral_const]; simp
    have hAE := (integral_eq_zero_iff_of_nonneg_ae (f := fun w => 1-f w) (by
      filter_upwards with w; dsimp only [f]; split_ifs <;> norm_num) ((integrable_const _).sub hi)).mp hDiff
    filter_upwards [hAE] with w hw hBad
    change 1-f w = 0 at hw
    simp [f,hBad] at hw
  refine ⟨hAlive,?_⟩
  intro t b hb
  let r : NNReal := (t:ℝ).toNNReal * c.toNNReal
  have hr : (r:ℝ) = (t:ℝ)*c := by simp [r,Real.coe_toNNReal _ hc.le]
  have hR (a : ℝ) (ha : 0 ≤ a) : (∫ w, Real.exp (-a*H r w) ∂P) = Real.exp (-(r:ℝ)*φ a) := by
    rw [← hLap r a ha]
    apply integral_congr_ae
    filter_upwards [hAlive r] with w hw
    simp [hw]
  have hInt : Integrable (fun w => Real.exp (-H r w)) P := by
    by_contra hn
    have h1 := hR 1 zero_le_one
    simp only [neg_one_mul] at h1
    rw [integral_undef hn] at h1
    exact (Real.exp_ne_zero _) h1.symm
  have hHm : AEMeasurable (H r) P := by
    have h := (Real.measurable_log.comp_aemeasurable hInt.aestronglyMeasurable.aemeasurable).neg
    refine h.congr ?_
    filter_upwards with w
    change -(Real.log (Real.exp (-(H r w)))) = H r w
    simp
  have hTransfer : (P.map (X t)) = P.map (H r) := by
    apply Measure.ext_of_charFun
    funext ξ
    rw [charFun_apply_real,charFun_apply_real,integral_map (hXm t).aemeasurable (by fun_prop),
      integral_map hHm (by fun_prop)]
    have hH' : (∫ w, Complex.exp (Complex.I*(ξ:ℂ)*(H r w:ℂ)) ∂P) =
        Complex.exp (-(↑(r:ℝ):ℂ)*k ξ) := by
      rw [← hH r ξ]
      apply integral_congr_ae
      filter_upwards [hAlive r] with w hw
      simp [hw]
    calc
      _ = ∫ w, Complex.exp (Complex.I * (↑(ξ*X t w):ℂ)) ∂P := by
        apply integral_congr_ae; filter_upwards with w
        congr 1; push_cast; ring
      _ = _ := hX t ξ
      _ = Complex.exp (-(↑(r:ℝ):ℂ)*k ξ) := by rw [← hk ξ,hr]; push_cast; congr 1; ring
      _ = _ := by
        rw [← hH']
        apply integral_congr_ae; filter_upwards with w
        congr 1; push_cast; ring
  have hU : (∫ w, Real.exp (-b*X t w) ∂P) = ∫ w, Real.exp (-b*H r w) ∂P := by
    let g (x : ℝ) := Real.exp (-b*x)
    have hg : Measurable g := by dsimp [g]; fun_prop
    calc
      _ = ∫ y, g y ∂P.map (X t) := (integral_map (hXm t).aemeasurable hg.aestronglyMeasurable).symm
      _ = ∫ y, g y ∂P.map (H r) := by rw [hTransfer]
      _ = _ := integral_map hHm hg.aestronglyMeasurable
  rw [hU,hR b hb,hr]
  congr 1; ring
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem pureFactorNormalizationForScaledHeightV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (ψ k : ℝ → ℂ) (c : ℝ)
    (hNZ : ∃ ξ, ψ ξ ≠ 0)
    (hX : ∀ (t : NNReal) (ξ : ℝ), (∫ w, Complex.exp (Complex.I * (↑(ξ*X t w):ℂ)) ∂P)
      = Complex.exp (-(↑(t:ℝ):ℂ)*ψ ξ))
    (A : Set Ω) (hA : P A = ENNReal.ofReal (Real.exp (-c)))
    (hn : ∀ ξ : ℝ, k ξ*(c:ℂ)=ψ ξ) :
    0 < c ∧ k 0 = 0 ∧ ∀ ξ : ℝ, (c:ℂ)*k ξ = ψ ξ := by
  have h0 : 0 ≤ c := by
    have h := measure_mono (μ:=P) (subset_univ A)
    rw [hA,measure_univ] at h
    have he : Real.exp (-c) ≤ 1 := by simpa only [ENNReal.ofReal_le_one] using h
    exact neg_nonpos.mp (Real.exp_le_one_iff.mp he)
  have hc : 0 < c := by
    by_contra hnpos
    have he : c = 0 := le_antisymm (le_of_not_gt hnpos) h0
    obtain ⟨ξ,hξ⟩ := hNZ
    exact hξ (by simpa [he] using (hn ξ).symm)
  have hp : ψ 0 = 0 := by
    apply complexExponentialSemigroupParameterUniqueV1
    intro r hr
    have h := hX r.toNNReal 0
    simpa [Real.coe_toNNReal _ hr] using h.symm
  refine ⟨hc,?_,fun ξ => (mul_comm _ _).trans (hn ξ)⟩
  have h := (hn 0).trans hp
  exact (mul_eq_zero.mp h).resolve_right (by exact_mod_cast hc.ne')
open Set MeasureTheory ProbabilityTheory Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
private theorem reflectedSubordinatorMaximumAlwaysZeroV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
    (hMon : ∀ᵐ w ∂P, Monotone (fun t => X t w)) :
    ∀ᵐ w ∂P, ∀ t : NNReal, runningMaximum (fun s w => -X s w) t w = 0 := by
  filter_upwards [hX.2.1,hMon] with w h0 hm t
  let S := (fun s : NNReal => -X s w) '' Icc 0 t
  have hmem : (0:ℝ) ∈ S := ⟨0,⟨le_rfl,zero_le⟩,by simp [h0]⟩
  have hb : ∀ y ∈ S, y ≤ 0 := by
    rintro y ⟨s,hs,rfl⟩
    have h := hm (show (0:NNReal) ≤ s from zero_le)
    change X 0 w ≤ X s w at h
    rw [h0] at h
    exact neg_nonpos.mpr h
  exact le_antisymm (csSup_le ⟨0,hmem⟩ hb) (le_csSup ⟨0,hb⟩ hmem)

private theorem downwardFactorConstantForIncreasingRealLevyV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
    (hMon : ∀ᵐ w ∂P, Monotone (fun t => X t w))
    (D : NNReal → Ω → NNReal) (k : ℂ → ℂ)
    (hDown : ∀ t : NNReal, ∀ ξ : ℝ,
      (∫ w, let u := inverseLocalTime D t w
        if u = ⊤ then 0 else Complex.exp (-(Complex.I*(ξ:ℂ))*
          (runningMaximum (fun t w => -X t w) (u.untopD 0) w : ℂ)) ∂P) =
        Complex.exp (-(↑(t:ℝ):ℂ)*k (Complex.I*(ξ:ℂ))))
    (hLaw : ∀ t : NNReal,
      (∫ w, (if inverseLocalTime D t w = ⊤ then (0:ℝ) else 1) ∂P) =
        Real.exp (-(t:ℝ)*(k 0).re)) :
    (∀ ξ : ℝ, k (Complex.I*(ξ:ℂ)) = ((k 0).re : ℂ)) ∧
    ∀ t : NNReal, P {w | inverseLocalTime D t w ≠ ⊤} = ENNReal.ofReal (Real.exp (-(t:ℝ)*(k 0).re)) := by
  classical
  have hMax := reflectedSubordinatorMaximumAlwaysZeroV1 P X hX hMon
  constructor
  · intro ξ
    apply complexExponentialSemigroupParameterUniqueV1
    intro r hr
    let t := r.toNNReal
    let f (w : Ω) : ℝ := if inverseLocalTime D t w = ⊤ then 0 else 1
    have hImp := hDown t ξ
    have h : (∫ w, (f w : ℂ) ∂P) = Complex.exp (-(↑(t:ℝ):ℂ)*k (Complex.I*(ξ:ℂ))) := by
      refine Eq.trans ?_ hImp
      apply integral_congr_ae
      filter_upwards [hMax] with w hw
      simp only [f,hw,Complex.ofReal_zero,mul_zero,Complex.exp_zero]
      split_ifs <;> simp
    rw [integral_complex_ofReal,show (∫ w, f w ∂P) = _ from hLaw t,Complex.ofReal_exp] at h
    push_cast at h
    simpa only [t,Real.coe_toNNReal _ hr] using h.symm
  · intro t
    let A := {w | inverseLocalTime D t w ≠ ⊤}
    let f (w : Ω) : ℝ := if inverseLocalTime D t w = ⊤ then 0 else 1
    have hF : (∫ w, f w ∂P) = Real.exp (-(t:ℝ)*(k 0).re) := hLaw t
    have hi : Integrable f P := by
      by_contra hn
      rw [integral_undef hn] at hF
      exact (Real.exp_ne_zero _) hF.symm
    let g := hi.aestronglyMeasurable.mk f
    have hg : Measurable g := hi.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    let B := {w | g w = 1}
    have hm : MeasurableSet B := measurableSet_eq_fun hg measurable_const
    have hAE := hi.aestronglyMeasurable.ae_eq_mk
    have hB : P A = P B := measure_congr (by
      filter_upwards [hAE] with w hw
      change f w = g w at hw
      change (inverseLocalTime D t w ≠ ⊤) = (g w = 1)
      rw [← hw]; by_cases h : inverseLocalTime D t w = ⊤ <;> simp [f,h])
    have h' : (∫⁻ w, ENNReal.ofReal (f w) ∂P) = ENNReal.ofReal (Real.exp (-(t:ℝ)*(k 0).re)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi (by
        filter_upwards with w; dsimp [f]; split_ifs <;> norm_num),hF]
    change P A = _
    rw [hB,← h']
    calc
      P B = ∫⁻ w, B.indicator (fun _ => (1:ENNReal)) w ∂P := (lintegral_indicator_one hm).symm
      _ = _ := by
        apply lintegral_congr_ae
        filter_upwards [hAE] with w hw
        change f w = g w at hw
        by_cases hh : inverseLocalTime D t w = ⊤
        · have he : w ∉ B := by change g w ≠ 1; rw [← hw]; simp [f,hh]
          simp [indicator_of_notMem he,f,hh]
        · have he : w ∈ B := by change g w = 1; rw [← hw]; simp [f,hh]
          simp [indicator_of_mem he,f,hh]
open MeasureTheory Kyprianou.Ch06 Kyprianou.Ch05 Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Lup Ldown : NNReal → Omega → NNReal)
    (b : Real) (sigma2 : NNReal)
    (Pi PiH Uhat : Measure Real)
    (etaUp driftUp : Real) (phiUp : Real → Real)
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
    (hHTriplet : Kyprianou.Ch05.IsKilledLaplaceTriplet
      etaUp driftUp PiH phiUp)
    (hAscendingLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega,
        let tau := Kyprianou.Ch06.inverseLocalTime Lup t omega
        if tau = ⊤ then (0 : Real)
        else Real.exp (-theta *
          Kyprianou.Ch06.runningMaximum X (tau.untopD 0) omega) ∂P) =
      Real.exp (-(t : Real) * phiUp theta))
    (hAscendingExponent : ∀ theta : Real, 0 ≤ theta →
      kappaUp (theta : Complex) = (phiUp theta : Complex))
    (hDescendingLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega,
        let tau := Kyprianou.Ch06.inverseLocalTime Ldown t omega
        if tau = ⊤ then (0 : Real)
        else Real.exp (-theta *
          Kyprianou.Ch06.runningMaximum (fun s w => -X s w)
            (tau.untopD 0) omega) ∂P) =
      Real.exp (-(t : Real) *
        (kappaDown (theta : Complex)).re))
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
          ∂volume)
    (U : Measure ℝ)
    (hU : ∀ B : Set ℝ, MeasurableSet B → U B = ∫⁻ r : ℝ in Set.Ici 0,
        P {w | let t := inverseLocalTime Lup r.toNNReal w
          t ≠ ⊤ ∧ runningMaximum X (t.untopD 0) w ∈ B} ∂volume) 
    (hSub : IsSubordinatorProcess P X)
    (hPhi : 0 < phiUp 1)
    (hULap : ∀ b : ℝ, 0 < b → (∫⁻ h, ENNReal.ofReal (Real.exp (-b*h)) ∂U) = (ENNReal.ofReal (phiUp b))⁻¹) :
    ∀ x y : ℝ, 0 < x → 0 < y →
      (let death : Omega → WithTop NNReal := fun _ => ⊤
       P {w | let t := Kyprianou.Ch05.passageFiniteTime X death x w
         Kyprianou.Ch05.PassageFinite X death x w ∧ y < X t w - x}) =
      ∫⁻ h in Set.Icc 0 x, PiH (Set.Ioi (y+x-h)) ∂U := by

  classical
  let c : ℝ := (kappaDown 0).re
  let τ (r : NNReal) (w : Omega) := inverseLocalTime Lup r w
  let H (r : NNReal) (w : Omega) := runningMaximum X ((τ r w).untopD 0) w
  let k (ξ : ℝ) := kappaUp (-(Complex.I*(ξ:ℂ)))
  have hd0 (t : NNReal) : (∫ w, (if inverseLocalTime Ldown t w = ⊤ then (0:ℝ) else 1) ∂P) =
      Real.exp (-(t:ℝ)*c) := by simpa [c] using hDescendingLaw t 0 le_rfl
  obtain ⟨hDown,hSurvive⟩ := downwardFactorConstantForIncreasingRealLevyV1 P X hX hSub.2 Ldown
    kappaDown hDownCharacteristic hd0
  have hA : P {w | inverseLocalTime Ldown 1 w ≠ ⊤} = ENNReal.ofReal (Real.exp (-c)) := by
    simpa [c] using hSurvive 1
  obtain ⟨hc,hk0,hk⟩ := pureFactorNormalizationForScaledHeightV1 P X Psi k c
    (noncompoundCharacteristicExponentNotZeroV1 P X hX hNonCompound Psi hPsi) hPsi _ hA (fun ξ => by
      simpa only [k,← hDown ξ,c] using hWienerHopfNormalization ξ)
  obtain ⟨_,hlaw⟩ := pureAscendingScaledMarginalLaplaceFromBoundaryV1 P X H τ hX.1 phiUp k Psi c hc
    hk0 hk hPsi hUpCharacteristic hAscendingLaw
  have h0 : phiUp 0 = 0 := by
    have h := hlaw 1 0 le_rfl
    have he : Real.exp 0 = Real.exp (-(c*phiUp 0)) := by simpa using h
    have he' := Real.exp_injective he
    exact (mul_eq_zero.mp (by linarith : c*phiUp 0=0)).resolve_left hc.ne'
  have he : etaUp = 0 := by
    have h := hHTriplet.2.2.2.2 0 le_rfl
    simpa using h.symm.trans h0
  subst etaUp
  have hp (b : ℝ) (hb : 0 < b) : 0 < phiUp b :=
    Kyprianou.Ch05.nonzeroUnkilledLaplaceExponentPositiveV1 driftUp PiH phiUp hHTriplet hPhi b hb
  let Z (t : NNReal) (w : Omega) := if t = 0 then 0 else X t w
  have hZ := Kyprianou.Ch06.Bridges.subordinatorToPublished P X hSub
  have hEq : ∀ᵐ w ∂P, ∀ t, Z t w = X t w := by
    filter_upwards [hX.2.1] with w hw t
    by_cases ht : t = 0 <;> simp [Z,ht,hw]
  let Zleft (t : NNReal) (w : Omega) := Function.leftLim (fun s => Z s w) t
  have hL : Kyprianou.Ch05.IsLeftLimitVersion P Z Zleft := by
    filter_upwards [hZ.2] with w hw t _
    exact hw.tendsto_leftLim t
  intro x y hx hy
  exact pureOriginalKernelFromScaledHeightExponentV1 P X hSub Z hZ hEq driftUp c PiH U phiUp
    hHTriplet hc hp hlaw hULap x y hx hy Zleft hL

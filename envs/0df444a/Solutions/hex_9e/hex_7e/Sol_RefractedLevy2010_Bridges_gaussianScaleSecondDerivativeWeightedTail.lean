-- Prove2me | solution 1 for RefractedLevy2010.Bridges.gaussianScaleSecondDerivativeWeightedTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:06:06.805596+00:00
-- url     : https://prove2.me/submissions/0e257f7c-521c-48bb-8b8e-eab2d9de9eab

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_75.hex_45.Def_LeanLevy_RandomMeasure_TimeSpacePoisson
import Theorems.hex_d0.hex_1b.Thm_ProbabilityTheory_IsLevyMeasure_sigmaFinite
import Theorems.hex_6e.hex_1d.Thm_RefractedLevy2010_Bridges_gaussianGeneratorWeightedDomination
import Theorems.hex_42.hex_77.Thm_RefractedLevy2010_Bridges_weightedTaylorJumpIntegralBound
import Theorems.hex_47.hex_b3.Thm_RefractedLevy2010_Bridges_lIntegralTruncationAbsorption

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 900000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (W : ℝ → ℝ) (hW : Monotone W) (hn : ∀ x,0≤W x)
    (hC : ContDiffOn ℝ 2 W (Ioi 0))
    (hσ : 0<X.σ) (q b r : ℝ) (hq : 0≤q) (hb : 0<b) (hr : 0≤r)
    (hGen : ∀ x>0,X.generator W x-q*W x=0)
    (hI₀ : IntegrableOn (fun z=>Real.exp (-r*z)*W z) (Ioi b))
    (hI₁ : IntegrableOn (fun z=>Real.exp (-r*z)*deriv W z) (Ioi b)) :
    IntegrableOn (fun z=>Real.exp (-r*z)*iteratedDeriv 2 W z) (Ioi b) := by
  let ν := X.ν
  let k := X.σ^2/2
  let α := ENNReal.ofReal k
  have hk : 0<k := by dsimp only [k]; positivity
  have hα : 0<α := ENNReal.ofReal_pos.mpr hk
  have hν : IsLevyMeasure ν :=
    ⟨measure_mono_null (singleton_subset_iff.mpr (mem_Ici.mpr le_rfl)) X.ν_Ici,X.ν_integrable⟩
  letI := hν.sigmaFinite
  let η (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hη : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hS := tendsto_lintegral_slice_sq hν
  obtain ⟨n,hnb,hnL⟩ := (((tendsto_order.mp hη).2 b hb).and ((tendsto_order.mp hS).2 α hα)).exists
  let ε := η n
  have hε : 0<ε := by dsimp only [ε,η]; positivity
  have hε₁ : ε≤1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let S := Ioo (-ε) 0
  let β := ∫⁻ y in S,ENNReal.ofReal (y^2) ∂ν
  have hβ : β<α := by
    refine (lintegral_mono_set (show S ⊆ Ioo (-1:ℝ) 1 ∩ {x : ℝ | |x| < ((n:ℝ)+1)⁻¹} from ?_)).trans_lt hnL
    intro z hz
    have hY : z∈Ioo (-ε) 0 := hz
    refine ⟨⟨by linarith [hY.1,hε₁],hY.2.trans zero_lt_one⟩,?_⟩
    rw [mem_setOf_eq,abs_of_neg hY.2]
    change -z < ((n:ℝ)+1)⁻¹
    have e : ε=((n:ℝ)+1)⁻¹ := one_div _
    linarith [hY.1,e]
  have hFin : ν (Iic (-ε))<⊤ := by
    refine (measure_mono (show Iic (-ε) ⊆ {z : ℝ | ε≤|z|} from ?_)).trans_lt
      (hν.measure_setOf_abs_ge_lt_top hε)
    intro z hz
    have H : z≤ -ε := hz
    rw [mem_setOf_eq,abs_of_neg (H.trans_lt (neg_neg_of_pos hε))]
    linarith
  let M := (ν (Iic (-ε))).toReal
  let g (z : ℝ) := ENNReal.ofReal (Real.exp (-r*z)*|deriv (deriv W) z|)
  let K (z : ℝ) := ENNReal.ofReal (Real.exp (-r*z)*((q+M)*W z+(|X.c|+M)*|deriv W z|))
  have hgm : Measurable g := ((measurable_id.const_mul (-r)).exp.mul (measurable_deriv _).abs).ennreal_ofReal
  have hKm : Measurable K := ((measurable_id.const_mul (-r)).exp.mul
    ((hW.measurable.const_mul _).add ((measurable_deriv W).abs.const_mul _))).ennreal_ofReal
  have hCont : ContinuousOn (deriv (deriv W)) (Ioi 0) :=
    ((hC.deriv_of_isOpen (m := 1) isOpen_Ioi (by decide)).deriv_of_isOpen
      (m := 0) isOpen_Ioi (by decide)).continuousOn
  have hLocal (s t : ℝ) (hs : 0<s) : (∫⁻ z in Ioc s t,g z)<⊤ := by
    have HH : IntegrableOn (fun z=>Real.exp (-r*z)*|deriv (deriv W) z|) (Icc s t) :=
      let hE : Continuous (fun z : ℝ=>Real.exp (-r*z)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      (hE.continuousOn.mul ((hCont.mono fun z hz=>hs.trans_le hz.1).abs)).integrableOn_Icc
    exact (HH.mono_set Ioc_subset_Icc_self).lintegral_lt_top
  have hKInt : (∫⁻ z in Ioi b,K z)<⊤ := by
    have hD₁ : IntegrableOn (fun z=>Real.exp (-r*z)*|deriv W z|) (Ioi b) := by
      simp_rw [abs_of_nonneg hW.deriv_nonneg]
      exact hI₁
    have i : IntegrableOn (fun z=>Real.exp (-r*z)*((q+M)*W z+(|X.c|+M)*|deriv W z|)) (Ioi b) := by
      simp_rw [mul_add,show ∀ z,Real.exp (-r*z)*((q+M)*W z)=
        (q+M)*(Real.exp (-r*z)*W z) by intro; ring,
        show ∀ z,Real.exp (-r*z)*((|X.c|+M)*|deriv W z|)=
        (|X.c|+M)*(Real.exp (-r*z)*|deriv W z|) by intro; ring]
      exact (hI₀.const_mul (q+M)).add (hD₁.const_mul (|X.c|+M))
    exact i.lintegral_lt_top
  let C := (∫⁻ z in Ioi b,K z)+β*(∫⁻ z in Ioc (b-ε) b,g z)
  have hC' : C≠⊤ := ENNReal.add_ne_top.mpr ⟨hKInt.ne,
    ENNReal.mul_ne_top (ne_top_of_lt hβ) (hLocal _ _ (sub_pos.mpr hnb)).ne⟩
  have hBound (T : ℝ) (hT : b≤T) : α*(∫⁻ z in Ioc b T,g z) ≤ C+β*(∫⁻ z in Ioc b T,g z) := by
    let Sml (x : ℝ) := ∫⁻ y in Ioo (-ε) 0,ENNReal.ofReal
      (Real.exp (-r*x)*|W (x+y)-W x-deriv W x*y|) ∂ν
    have hSml : (∫⁻ x in Ioc b T,Sml x) ≤ β*(∫⁻ z in Ioc (b-ε) T,g z) :=
      Bridges.weightedTaylorJumpIntegralBound W hC r b T ε hr hnb hε ν hW.measurable
    rw [← lintegral_const_mul _ hgm]
    have H₁ : (∫⁻ z in Ioc b T,α*g z)≤ (∫⁻ z in Ioc b T,K z+Sml z) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume)] with z hz
      have gh := hGen z (hb.trans hz.1)
      simpa only [α,k,g,K,M,Sml,iteratedDeriv_succ,iteratedDeriv_one,iteratedDeriv_zero] using
        Bridges.gaussianGeneratorWeightedDomination X W hW hn q r ε z hq hε hε₁ hFin gh
    have hK : (∫⁻ z in Ioc b T,K z) ≤ ∫⁻ z in Ioi b,K z := lintegral_mono_set Ioc_subset_Ioi_self
    have hU : Ioc (b-ε) T = Ioc (b-ε) b ∪ Ioc b T :=
      (Set.Ioc_union_Ioc_eq_Ioc (sub_le_self _ hε.le) hT).symm
    have hd : Disjoint (Ioc (b-ε) b) (Ioc b T) := Ioc_disjoint_Ioc_of_le le_rfl
    apply H₁.trans
    rw [lintegral_add_left hKm]
    have h := add_le_add hK hSml
    rw [hU,lintegral_union measurableSet_Ioc hd,mul_add] at h
    simpa only [C,add_assoc] using h
  have hTail := Bridges.lIntegralTruncationAbsorption g b α β C ENNReal.ofReal_ne_top hβ hC'
    (fun t _=>hLocal _ t hb) hBound
  have hm₂ : Measurable (iteratedDeriv 2 W) := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_one,iteratedDeriv_zero] using (measurable_deriv (deriv W))
  refine ⟨((measurable_id.const_mul (-r)).exp.mul hm₂).aestronglyMeasurable,?_⟩
  change (∫⁻ z in Ioi b,‖Real.exp (-r*z)*iteratedDeriv 2 W z‖ₑ)<⊤
  simpa only [Real.enorm_eq_ofReal_abs,abs_mul,abs_of_nonneg (Real.exp_nonneg _),
    iteratedDeriv_succ,iteratedDeriv_zero,iteratedDeriv_one,g] using hTail

-- Prove2me | solution 1 for Noba2021.lemma5_8
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T21:19:19.422729+00:00
-- url     : https://prove2.me/submissions/a55af971-9a96-44b2-85d7-a6e459233988

import Theorems.hex_87.hex_e1.Thm_Noba2021_lemma5_7
import Theorems.hex_62.hex_c4.Thm_Noba2021_lemma5_4
import Theorems.hex_5d.hex_23.Thm_Noba2021_candidate_properties
import Theorems.hex_2e.hex_1c.Thm_Noba2021_Bridges_candidateFullDensityProfile
import Theorems.hex_9b.hex_4e.Thm_Noba2021_Bridges_boundedAntitonePrimitiveGlobalShape
import Theorems.hex_ef.hex_24.Thm_Noba2021_Bridges_controlSlopeConsequences
import Theorems.hex_48.hex_7f.Thm_Noba2021_Bridges_candidateBarrierOccupationIdentity
import Theorems.hex_f8.hex_36.Thm_Noba2021_lemma4_1
import Theorems.hex_36.hex_28.Thm_Noba2021_Bridges_generatorExteriorContinuous
import Theorems.hex_3b.hex_fe.Thm_Noba2021_Bridges_generatorPatchRightContinuous
import Theorems.hex_98.hex_c5.Thm_Noba2021_Bridges_bvInteriorBoundaryGeneratorNonnegative
import Theorems.hex_85.hex_56.Thm_Noba2021_Bridges_ubvInteriorBoundaryGeneratorNonnegative
import Theorems.hex_2c.hex_40.Thm_Noba2021_Bridges_zeroBarrierGeneratorAnchor
import Theorems.hex_08.hex_bd.Thm_Noba2021_Bridges_generatorConcaveAboveBarrier
import Theorems.hex_f7.hex_a4.Thm_Noba2021_Bridges_bvUncompensatedMarginalChar
import Theorems.hex_38.hex_0e.Thm_Noba2021_Bridges_discountedReserveOccupationMeasure
import Theorems.hex_c4.hex_51.Thm_Noba2021_Bridges_exteriorGeneratorFromExpectedOccupation
import Theorems.hex_04.hex_de.Thm_Noba2021_generator_integrable
import Theorems.hex_bb.hex_f0.Thm_Noba2021_finite_first_moment
import Mathlib
import Theorems.hex_93.hex_d1.Thm_Noba2021_Bridges_leftPrimitiveSlopeAtEndpoint
import Theorems.hex_6e.hex_7b.Thm_Noba2021_Bridges_bvGeneratorUncompensated
import Theorems.hex_d3.hex_1e.Thm_Noba2021_Bridges_bvUncompensatedJumpContinuousGlobal
import Theorems.hex_af.hex_b4.Thm_Noba2021_Bridges_bvPositiveDriftImmediatePassage
import Theorems.hex_9f.hex_a7.Thm_Noba2021_Bridges_regularUpperExitLeftLimits
import Theorems.hex_5a.hex_0c.Thm_Noba2021_Bridges_barrierReserveIntegral
import Theorems.hex_72.hex_bd.Thm_Noba2021_Bridges_exitPayoffsMonotone

open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

private theorem upperDensityLimitForExteriorGenerator {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (hBV : BV M) (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (a q β : ℝ) (ha : 0<a) (hq : 0<q) (d e : ℝ → ℝ) (L : ℝ≥0)
    (hw : LipschitzWith L (v M q β a)) (hC : Cline1 (v M q β a) d)
    (hG : ∀ x∈Ioo (0:ℝ) a, generator M (v M q β a) d e x-q*v M q β a x=0)
    (hDrift : 0 < M.γ-(∫ z in {z : ℝ | |z|<1}, z ∂M.ν)) :
    Tendsto d (𝓝[<] a) (𝓝 1) := by
  let w := v M q β a
  let b := M.γ-(∫ z in {z : ℝ | |z|<1}, z ∂M.ν)
  let J (x : ℝ) := ∫ z,w (x+z)-w x ∂M.ν
  let D (x : ℝ) := (q*w x-J x)/b
  have hb : 0<b := hDrift
  have hJ : Continuous J := Noba2021.Bridges.bvUncompensatedJumpContinuousGlobal M.ν
    (Noba2021.Bridges.bvUncompensatedMarginalChar M hBV hBig).1 w L hw
  have hD : Continuous D := ((hw.continuous.const_mul q).sub hJ).div_const b
  have hEq (x : ℝ) (hx : x∈Ioo 0 a) : d x=D x := by
    have H := hG x hx
    rw [Noba2021.Bridges.bvGeneratorUncompensated M hBV hBig w L hw d e x] at H
    change b*d x+J x-q*w x=0 at H
    unfold D
    apply (eq_div_iff hb.ne').mpr
    linarith
  have hP (x : ℝ) (hx : x∈Ioo 0 a) : w a-w x=∫ z in x..a,D z := by
    rw [(hC.2.1.2.2 x hx.1 a ha hx.2.le).2]
    rw [intervalIntegral.integral_of_le hx.2.le,intervalIntegral.integral_of_le hx.2.le,
      integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioo] with z hz
    exact hEq z ⟨hx.1.trans hz.1,hz.2⟩
  have hQ := Noba2021.Bridges.leftPrimitiveSlopeAtEndpoint w D a (D a) ha
    (fun x hx => hD.intervalIntegrable _ _) hP (hD.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  let g (x : ℝ) := phiUp M q a x+β*phiDown M q a x
  obtain ⟨hU,hD'⟩ := Noba2021.Bridges.regularUpperExitLeftLimits M q a hq ha
    (Noba2021.Bridges.bvPositiveDriftImmediatePassage M hBV hBig hDrift)
  have hg : Tendsto g (𝓝[<] a) (𝓝 1) := by
    simpa only [g,mul_zero,add_zero] using hU.add (hD'.const_mul β)
  obtain ⟨hu,hl⟩ := Noba2021.Bridges.exitPayoffsMonotone M q a hq.le
  have hUI (x : ℝ) : IntervalIntegrable (phiUp M q a) volume x a := (hu.monotoneOn _).intervalIntegrable
  have hLI (x : ℝ) : IntervalIntegrable (phiDown M q a) volume x a := (hl.antitoneOn _).intervalIntegrable
  have hQ' := Noba2021.Bridges.leftPrimitiveSlopeAtEndpoint w g a 1 ha
    (fun x _ => (hUI x).add ((hLI x).const_mul β)) (fun x hx => by
      obtain ⟨hL,hR⟩ := Noba2021.Bridges.barrierReserveIntegral M hM q a x a hq ha hx.1.le hx.2.le le_rfl
      unfold g
      rw [intervalIntegral.integral_add (hUI x) ((hLI x).const_mul β),
        intervalIntegral.integral_const_mul,← hL,← hR]
      unfold w v
      ring) hg
  have hDa : D a=1 := tendsto_nhds_unique hQ hQ'
  have H : Tendsto D (𝓝[<] a) (𝓝 (D a)) := (hD.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio a)))
  rw [hDa] at H
  refine H.congr' ?_
  have hN : ∀ᶠ x in 𝓝[<] a,0<x := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ha)
  filter_upwards [hN,self_mem_nhdsWithin] with x hx hx'
  exact (hEq x ⟨hx,hx'⟩).symm

open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q)
    (hreg : ExitRegular M q) (β : ℝ) (hβ : 1 < β) :
    let a := candidate M q β
    let w := v M q β a
    ∃ d e : ℝ → ℝ, Cline1 w d ∧ (¬ BV M → Cline2 w d e) ∧
      (∀ x > 0, 1 ≤ d x ∧ d x ≤ β ∧ Integrable (jumpIntegrand w d x) M.ν) ∧
      (∀ x ≥ a, d x = 1 ∧ e x = 0) ∧
      (∀ x ∈ Ioo 0 a, generator M w d e x - q*w x = 0) ∧
      (∀ x > 0, a ≤ x → generator M w d e x - q*w x ≤ 0) := by
  classical
  dsimp only
  let a := candidate M q β
  let w := v M q β a
  obtain ⟨_,_,ha,hElig,_,_,_,_,hUb⟩ := Noba2021.candidate_properties P F M hM q hq hreg β hβ
  obtain ⟨d,e,hC,hC',hd,hde,hG⟩ := Noba2021.lemma5_7 P F M hM q hq hreg β hβ
  obtain ⟨_,hAff₀,hLower⟩ := Noba2021.lemma5_4 P F M hM q hq β a hElig
  have hAff (z : ℝ) (hz : a≤z) : w z=w a+z-a := hAff₀ z hz
  obtain ⟨D,_,hD,hDb,_,hP,_⟩ := Noba2021.Bridges.candidateFullDensityProfile P F M hM q hq hreg β hβ
  obtain ⟨hw,hW⟩ := Noba2021.Bridges.boundedAntitonePrimitiveGlobalShape w D β hD hDb hP
  let L : ℝ≥0 := ⟨β,zero_le_one.trans hβ.le⟩
  have hLip : LipschitzWith L w := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq,Real.dist_eq]
    exact (Noba2021.Bridges.controlSlopeConsequences w β L.coe_nonneg hw).1 x y
  have hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν :=
    ⟨measurable_abs.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall abs_nonneg)).mpr
        ((Noba2021.finite_first_moment P F M).1.mp hM.2)⟩
  let G (x : ℝ) := generator M w d e x-q*w x
  let g (x : ℝ) := if a ≤ x then G x else 0
  have hG₀ (x : ℝ) (hx : x∈Ioo 0 a) : G x=0 := (hG x hx).2
  have hGC := Noba2021.Bridges.generatorExteriorContinuous M hM hBig w d e L hLip hC hC' a q
    (fun h => (hUb h).1) hde
  obtain ⟨hgm,hgE,hgR,hgB⟩ := Noba2021.Bridges.generatorPatchRightContinuous G a ha hGC hG₀
  have hEq (x : ℝ) (hx : a ≤ x) : g x=G x := if_pos hx
  have hOcc (b : ℝ) (hb : Eligible M b) (hba : a ≤ b) :=
    Noba2021.Bridges.candidateBarrierOccupationIdentity P F M hM hBig q β hq hβ hreg d e
      a rfl w rfl hw hC hC' (fun z hz => by rw [hAff z hz]; ring) hLower g hgm hgE hgR hgB b hb hba
  have hUa : 0 ≤ g a := by
    rcases eq_or_lt_of_le ha with he|hp
    · have h0 : a=0 := he.symm
      obtain ⟨Y,_,hY,hO⟩ := hOcc a hElig le_rfl
      have hh : ∀ᵐ ω ∂P, ∀ t≥0,Y (ω,t)=0 := hY.mono (fun ω ho t ht =>
        le_antisymm ((ho.2.1 t ht).2.trans_eq h0) (ho.2.1 t ht).1)
      have h := Noba2021.Bridges.zeroBarrierGeneratorAnchor P (fun t ω => Y (ω,t)) g q hq hh
        (hO.symm.trans (show v M q β a a-w a=0 from sub_self _))
      exact (by simpa only [h0] using h : g a=0).ge
    rw [hEq _ le_rfl]
    by_cases hBV : BV M
    · exact Noba2021.Bridges.bvInteriorBoundaryGeneratorNonnegative M hM hBV hBig w d e L hLip a q hp
        hC (fun x hx => (hd x hx).1) (hde a le_rfl).1 hG₀
        (upperDensityLimitForExteriorGenerator M hM hBV hBig a q β hp hq d e L hLip hC hG₀)
    · have hD' : ∀ x∈Ioi (0:ℝ), d x=deriv w x := fun x hx => ((hC' hBV).2.2.1 x hx).deriv.symm
      have hAnti : AntitoneOn d (Ioi (0:ℝ)) := by
        intro x hx y hy hxy
        rw [hD' x hx,hD' y hy]
        have hW' : ConcaveOn ℝ (Ioi (0:ℝ)) w := hW.subset (subset_univ _) (convex_Ioi _)
        exact hW'.antitoneOn_deriv (fun t ht => ((hC' hBV).2.2.1 t ht).differentiableAt) hx hy hxy
      exact Noba2021.Bridges.ubvInteriorBoundaryGeneratorNonnegative M hM hBV w d e a q hp
        (hC' hBV) hAnti (hde a le_rfl).2 hG₀
  have hI := Noba2021.generator_integrable P F M hM w d e hC hC'
  have hIE (x : ℝ) (hx : a ≤ x) : Integrable (jumpIntegrand w d x) M.ν := by
    rcases eq_or_lt_of_le (ha.trans hx) with hz|hh
    · have hBV : BV M := by
        by_contra hv
        exact (lt_of_lt_of_le (hUb hv).1 hx).ne' hz.symm
      have hν := (Noba2021.Bridges.bvUncompensatedMarginalChar M hBV hBig).1
      let S : Set ℝ := {z : ℝ | |z|<1}
      have hZ : Integrable (S.indicator id) M.ν :=
        (integrable_indicator_iff (measurableSet_lt measurable_abs measurable_const)).mpr
          (hν.integrableOn.mono' measurable_id.aestronglyMeasurable (Eventually.of_forall fun z => by simp [Real.norm_eq_abs]))
      have hJ : Integrable (fun z => w (x+z)-w x) M.ν :=
        (hν.const_mul (L:ℝ)).mono'
          ((hLip.continuous.measurable.comp (measurable_const.add measurable_id)).sub measurable_const).aestronglyMeasurable
          (Eventually.of_forall (fun z => by simpa only [Real.norm_eq_abs,add_sub_cancel_left] using hLip.norm_sub_le (x+z) x))
      convert hJ.sub (hZ.const_mul (d x)) using 1
      funext z
      unfold jumpIntegrand S
      by_cases hz : |z|<1 <;> simp [hz]
    · exact hI x hh
  have hConc : ConcaveOn ℝ (Ici a) g :=
    (Noba2021.Bridges.generatorConcaveAboveBarrier M w d e a q hW hAff
      hde hIE).congr (fun x hx => (hEq x hx).symm)
  have hκ (b : ℝ) (hb : a < b) : ∃ μ : Measure ℝ,
      μ (Icc 0 b)ᶜ=0 ∧ 0<μ (Icc ((a+b)/2) b) ∧ Integrable g μ ∧ ∫ y,g y ∂μ ≤ 0 := by
    have hb' : 0 < b := ha.trans_lt hb
    obtain ⟨Y,hY,hYb,hEqV⟩ := hOcc b (Or.inl hb') hb.le
    obtain ⟨μ,hF,hS,hMpos,hE⟩ := Noba2021.Bridges.discountedReserveOccupationMeasure P
      (fun t ω => Y (ω,t)) a b q hb hb'.le hq hY hYb
    letI := hF
    obtain ⟨C,hC₀,hBound⟩ := hgB b hb'.le
    have hInt : Integrable g μ := Integrable.of_bound hgm.aestronglyMeasurable C
      ((ae_iff.mpr hS).mono (by intro x hh; rw [Real.norm_eq_abs]; exact hBound x hh))
    refine ⟨μ,hS,hMpos,hInt,?_⟩
    rw [hE g hgm hInt,← hEqV]
    exact sub_nonpos.mpr (Noba2021.lemma4_1 P F M hM q hq hreg β hβ b b (Or.inl hb'))
  let μ (b : ℝ) : Measure ℝ := if h : a < b then (hκ b h).choose else 0
  have HH (b : ℝ) (hb : a < b) := (hκ b hb).choose_spec
  have H (b : ℝ) (hb : a < b) : μ b = (hκ b hb).choose := dif_pos hb
  have hU := Noba2021.Bridges.exteriorGeneratorFromExpectedOccupation g a ha hgm hConc hUa
    (fun x hx => if_neg hx.2.not_ge) μ
    (fun b hb => (H b hb).symm ▸ (HH b hb).1)
    (fun b hb => (H b hb).symm ▸ (HH b hb).2.1)
    (fun b hb => (H b hb).symm ▸ (HH b hb).2.2.1)
    (fun b hb => (H b hb).symm ▸ (HH b hb).2.2.2)
  exact ⟨d,e,hC,hC',fun x hx => ⟨(hd x hx).1,(hd x hx).2,hI x hx⟩,hde,hG₀,
    fun x _ hx => by change G x ≤ 0; rw [← hEq x hx]; exact hU x hx⟩

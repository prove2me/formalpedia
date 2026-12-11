-- Prove2me | solution 1 for Mata2024.Bridges.originalBarrierFiniteGeneratorLedgerFromUnitMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:52:41.798787+00:00
-- url     : https://prove2.me/submissions/37565505-0638-424b-b6c1-760843490669

import Theorems.hex_4d.hex_38.Thm_Mata2024_Bridges_admissibleFiniteCashFromUnitMoment
import Theorems.hex_8d.hex_cb.Thm_Mata2024_Bridges_finiteBarrierSmoothedActualLedgerFromUnitMoment
import Theorems.hex_3e.hex_cb.Thm_Noba2021_Bridges_triplePositiveAverageRegularity
import Theorems.hex_a9.hex_e5.Thm_Noba2021_Bridges_triplePositiveAverageAffineExterior
import Theorems.hex_e3.hex_ff.Thm_Noba2021_Bridges_triplePositiveAverageGeneratorExact
import Theorems.hex_fd.hex_63.Thm_Noba2021_Bridges_rightAveragedGeneratorOccupationConverges
import Theorems.hex_c6.hex_75.Thm_Noba2021_Bridges_expectedSmoothedLowerCorrectionVanishes
import Theorems.hex_a5.hex_b8.Thm_Noba2021_Bridges_rightSmoothedDerivativeAtZero
import Theorems.hex_3c.hex_21.Thm_Noba2021_Bridges_uniformPayoffSmoothingExpectationLimit
import Theorems.hex_1e.hex_69.Thm_Noba2021_Bridges_stieltjesAtomicSupportPositiveJumpAE
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Integrable (M.X 1) P)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (q x β : ℝ) (hq : 0<q) (hβ : 1≤β) (π : Policy Ω) (hπ : Admissible M q x π)
    (b T : ℝ≥0) (hT : 0<T)
    (hA : ∀ᵐ ω ∂P, ∀ t, reserve M x π t ω∈Icc 0 (b:ℝ))
    (w d e : ℝ → ℝ) (hw : Slopes w β) (hC : Cline1 w d) (hC' : ¬BV M → Cline2 w d e)
    (a : ℝ) (ha : a≤(b:ℝ)) (hAff : ∀ z ≥ a,w z=w a+(z-a))
    (hLower : ∀ z≤0,w z=w 0+β*z)
    (g : ℝ → ℝ) (hg : Measurable g)
    (hGen : ∀ t>0,g t=generator M w d e t-q*w t)
    (hGR : ∀ t≥0, ContinuousWithinAt g (Ici t) t)
    (hBound : ∀ B≥0, ∃ C≥0, ∀ t∈Icc (0:ℝ) B, |g t| ≤ C)
    (Y : Ω×ℝ → ℝ) (hY : Measurable Y) (A B : Ω → StieltjesFunction ℝ)
    (hPath : ∀ᵐ ω ∂P,
      (∀ t : ℝ≥0, A ω t=π.L t ω ∧ B ω t=π.R t ω ∧ Y (ω,(t:ℝ))=reserve M x π t ω) ∧
      (A ω).measure=pathMeasure (fun t => π.L t ω) ∧
      (B ω).measure=pathMeasure (fun t => π.R t ω) ∧
      (A ω).measure ⟂ₘ (B ω).measure ∧
      (∀ᵐ s ∂(A ω).measure,Y (ω,s)=(b:ℝ)) ∧
      (∀ᵐ s ∂(B ω).measure,Y (ω,s)=0) ∧
      (∀ t, ContinuousWithinAt (fun s => Y (ω,s)) (Ici t) t) ∧
      (∀ t, ∃ l : ℝ,Tendsto (fun s => Y (ω,s)) (𝓝[<] t) (𝓝 l)) ∧
      (∀ t≥0,Y (ω,t)∈Icc 0 (b:ℝ)) ∧ π.L 0 ω=0 ∧ π.R 0 ω=0 ∧ Y (ω,0)=x)
    (hAt : Tendsto (fun t : ℝ => (w t-w 0)/t) (𝓝[>] 0) (𝓝 β) ∨
      ∀ᵐ ω ∂P, ∃ S : Set ℝ,S.Countable ∧ ((B ω).measure.restrict (Ioc 0 (T:ℝ))) Sᶜ=0) :
    let V (D : ℝ≥0 → Ω → ℝ) := (∫⁻ ω,
      ∫⁻ s in Icc (0:ℝ) (T:ℝ),ENNReal.ofReal (Real.exp (-q*s))
        ∂pathMeasure (fun u => D u ω) ∂P).toReal
    Real.exp (-q*(T:ℝ))*(∫ ω,w (Y (ω,(T:ℝ))) ∂P)-w x+V π.L-β*V π.R =
      ∫ ω, ∫ s in Ioc (0:ℝ) (T:ℝ),Real.exp (-q*s)*g (Y (ω,s)) ∂volume ∂P := by
  dsimp only
  let L : ℝ≥0 := ⟨β,zero_le_one.trans hβ⟩
  let ε (n : ℕ) := 1/((n:ℝ)+1)
  let Av (v : ℝ) (f : ℝ → ℝ) (t : ℝ) := (∫ s in v..2*v,f (t+s))/v
  let W (v : ℝ) := Av v (Av v (Av v w))
  let J (v : ℝ) := Av v (Av v (Av v g))
  let j (ω : Ω) (s : ℝ) := B ω s-Function.leftLim (B ω) s
  let K (n : ℕ) (ω : Ω) (s : ℝ) :=
    Real.exp (-q*s)*((if j ω s=0 then deriv (W (ε n)) 0 else
        (W (ε n) 0-W (ε n) (-j ω s))/j ω s)-β)
  have hp (n : ℕ) : 0<ε n := by unfold ε; positivity
  have ht : Tendsto ε atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),Eventually.of_forall hp⟩
  have hβ' := zero_lt_one.trans_le hβ
  have hS (v : ℝ) (hv : 0<v) := Noba2021.Bridges.triplePositiveAverageRegularity w β v hβ' hv hw
  have hW (x : ℝ) : Tendsto (fun v => W v x) (𝓝[>] (0:ℝ)) (𝓝 (w x)) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    have H := ((tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).const_mul (6*β)).eventually
      (gt_mem_nhds (show (6*β)*0<η by simpa using hη))
    filter_upwards [H,self_mem_nhdsWithin] with v hv hv'
    rw [Real.dist_eq]
    exact ((hS v hv').2.2.2.1 x).trans_lt hv
  have hSmooth (n : ℕ) := Noba2021.Bridges.triplePositiveAverageGeneratorExact M hBig w d e hC hC'
    β q (ε n) hβ' (hp n) hw
  have hEq (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
      generator M (W (ε n)) (deriv (W (ε n))) (iteratedDeriv 2 (W (ε n))) t-q*W (ε n) t =
        J (ε n) t := by
    rw [hSmooth n t ht]
    let F (z : ℝ) := generator M w d e z-q*w z
    have hA (f g : ℝ → ℝ) (x : ℝ) (hx : 0 ≤ x) (he : ∀ z>0,f z=g z) :
        Av (ε n) f x=Av (ε n) g x := by
      unfold Av
      congr 1
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le (by linarith [hp n] : ε n≤2*ε n)] at hs
      exact he _ (by linarith [hs.1,hp n])
    change Av (ε n) (Av (ε n) (Av (ε n) F)) t=J (ε n) t
    exact hA _ _ t ht (fun x hx => hA _ _ x hx.le (fun y hy => hA _ _ y hy.le (fun z hz => (hGen z hz).symm)))
  have hAff' (x y : ℝ) (hx : a ≤ x) (hy : a ≤ y) : w y-w x=y-x := by
    rw [hAff _ hx,hAff _ hy]
    ring
  let V (D : ℝ≥0 → Ω → ℝ) := (∫⁻ ω,
    ∫⁻ s in Icc (0:ℝ) (T:ℝ),ENNReal.ofReal (Real.exp (-q*s))
      ∂pathMeasure (fun u => D u ω) ∂P).toReal
  have hFin (n : ℕ) :
      AEStronglyMeasurable (fun ω => ∫ s in Ioc (0:ℝ) (T:ℝ),K n ω s ∂(B ω).measure) P ∧
      Real.exp (-q*(T:ℝ))*(∫ ω,W (ε n) (Y (ω,(T:ℝ))) ∂P)-W (ε n) x+V π.L-β*V π.R =
        (∫ ω, ∫ s in Ioc (0:ℝ) (T:ℝ),Real.exp (-q*s)*J (ε n) (Y (ω,s)) ∂volume ∂P)+
        (∫ ω, ∫ s in Ioc (0:ℝ) (T:ℝ),K n ω s ∂(B ω).measure ∂P) := by
    obtain ⟨hSl,hLip,hD,_,B₂,B₃,h₂,h₃,hb₂,hb₃⟩ := hS (ε n) (hp n)
    let cut := a-3*ε n
    have hcut : cut<(b:ℝ) := by unfold cut; linarith [hp n]
    have hA' (z : ℝ) (hz : cut ≤ z) : W (ε n) z=W (ε n) cut+(z-cut) := by
      have hh := Noba2021.Bridges.triplePositiveAverageAffineExterior w hC.1 a (ε n) (hp n) hAff'
      exact eq_add_of_sub_eq' (hh cut z le_rfl hz)
    have H := Mata2024.Bridges.finiteBarrierSmoothedActualLedgerFromUnitMoment M hM hBig q x β hq hβ π hπ b T hT hA
      (W (ε n)) hSl hLip hD cut hcut hA' B₂ B₃ h₂ h₃ hb₂ hb₃ Y A B
      (hPath.mono (fun ω ho => by
        rcases ho with ⟨hp,hAm,hBm,hSing,hCA,hCB,hR,hL,hU,hL₀,hR₀,hY₀⟩
        exact ⟨hp,hAm,hBm,hSing,hCA,hCB,hR,hL,hL₀,hR₀,hY₀⟩))
    refine ⟨H.1,H.2.trans ?_⟩
    congr 1
    apply integral_congr_ae
    filter_upwards [hPath] with ω ho
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioc] with t ht
    rw [hEq n _ (ho.2.2.2.2.2.2.2.2.1 _ ht.1.le).1]
  let μ (ω : Ω) := (B ω).measure
  have hI := Mata2024.Bridges.admissibleFiniteCashFromUnitMoment M hM q x hq.le π hπ T
  have hν : ∀ᵐ ω ∂P, μ ω (Ioc 0 (T:ℝ))<⊤ ∧ (μ ω (Ioc 0 (T:ℝ))).toReal≤π.R T ω := by
    filter_upwards [hPath] with ω ho
    change (B ω).measure (Ioc 0 (T:ℝ))<⊤ ∧ ((B ω).measure (Ioc 0 (T:ℝ))).toReal≤π.R T ω
    have hN : 0 ≤ π.R T ω := by
      have hh := (B ω).mono T.coe_nonneg
      rw [(ho.1 T).2.1,← NNReal.coe_zero,(ho.1 0).2.1,ho.2.2.2.2.2.2.2.2.2.2.1] at hh
      exact hh
    rw [(B ω).measure_Ioc,(ho.1 T).2.1,← NNReal.coe_zero,(ho.1 0).2.1,
      ho.2.2.2.2.2.2.2.2.2.2.1,sub_zero]
    exact ⟨ENNReal.ofReal_lt_top,le_of_eq (ENNReal.toReal_ofReal hN)⟩
  have hj : ∀ᵐ ω ∂P, ∀ᵐ s ∂(μ ω).restrict (Ioc 0 (T:ℝ)),0 ≤ j ω s :=
    Eventually.of_forall (fun ω => Eventually.of_forall (fun s =>
      sub_nonneg.mpr ((B ω).mono.leftLim_le le_rfl)))
  have hSlope : ∀ᵐ ω ∂P, ∀ᵐ s ∂(μ ω).restrict (Ioc 0 (T:ℝ)), j ω s=0 →
      Tendsto (fun v => deriv (W v) 0) (𝓝[>] (0:ℝ)) (𝓝 β) := by
    rcases hAt with h|h
    · have H := Noba2021.Bridges.rightSmoothedDerivativeAtZero w hC.1 β h
      exact Eventually.of_forall (fun _ => Eventually.of_forall (fun _ _ => H))
    · filter_upwards [h] with ω ho
      obtain ⟨S,hS,hN⟩ := ho
      filter_upwards [Noba2021.Bridges.stieltjesAtomicSupportPositiveJumpAE (B ω) (T:ℝ) S hS hN] with s hJ
      exact fun he => (hJ.ne' he).elim
  have hJm : ∀ᵐ ω ∂P, Measurable (j ω) := Eventually.of_forall (fun ω =>
    ((B ω).mono.measurable).sub ((B ω).mono.leftLim.measurable))
  have hCV := Noba2021.Bridges.expectedSmoothedLowerCorrectionVanishes P μ T q β hq.le hβ'.le
    (π.R T) hI.2.1 hν j hj w W hLower hW hSlope ε ht
    (fun n => (hS (ε n) (hp n)).2.1) hJm (fun n => (hFin n).1)
  have hBY : ∀ᵐ ω ∂P, ∀ s∈Ioc (0:ℝ) (T:ℝ),Y (ω,s)∈Icc 0 (b:ℝ) :=
    hPath.mono (fun ω ho t ht => ho.2.2.2.2.2.2.2.2.1 t ht.1.le)
  have hGO := Noba2021.Bridges.rightAveragedGeneratorOccupationConverges P Y hY q b T hq.le b.coe_nonneg
    hBY g hg hGR hBound
  have hE (n : ℕ) :
      (∫ ω, ∫ s in Ioc (0:ℝ) (T:ℝ), Real.exp (-q*s)*
        (generator M (W (ε n)) (deriv (W (ε n))) (iteratedDeriv 2 (W (ε n))) (Y (ω,s))
          - q*W (ε n) (Y (ω,s))) ∂volume ∂P) =
      ∫ ω, ∫ s in Ioc (0:ℝ) (T:ℝ),Real.exp (-q*s)*J (ε n) (Y (ω,s)) ∂volume ∂P := by
    apply integral_congr_ae
    filter_upwards [hBY] with ω ho
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioc] with t ht
    rw [hEq n _ (ho _ ht).1]
  have hWi : Integrable (fun ω => w (Y (ω,(T:ℝ)))) P := by
    have H := ((isCompact_Icc (a:=(0:ℝ)) (b:=(b:ℝ))).image hC.1).isBounded.subset_ball (0:ℝ)
    obtain ⟨K,hK⟩ := H
    refine Integrable.of_bound (hC.1.measurable.comp (hY.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable K ?_
    have hT' : (0:ℝ)<(T:ℝ) := NNReal.coe_pos.mpr hT
    filter_upwards [hBY] with ω ho
    have HH := hK (show w (Y (ω,(T:ℝ)))∈w '' Icc (0:ℝ) (b:ℝ) from
      ⟨_,ho _ ⟨hT',le_rfl⟩,rfl⟩)
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at HH
    simpa only [Real.norm_eq_abs] using HH.le
  have hWv := Noba2021.Bridges.uniformPayoffSmoothingExpectationLimit P (fun ω => Y (ω,(T:ℝ)))
    w (fun n => W (ε n)) hWi (fun n =>
      (((hS (ε n) (hp n)).2.1.continuous.measurable).comp
        (hY.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable)
    (fun n => 6*β*ε n)
    (by simpa only [mul_zero] using (ht.mono_right nhdsWithin_le_nhds).const_mul (6*β))
    (fun n => Eventually.of_forall (fun ω => (hS (ε n) (hp n)).2.2.2.1 (Y (ω,(T:ℝ)))))
  let V (D : ℝ≥0 → Ω → ℝ) := (∫⁻ ω,
    ∫⁻ s in Icc (0:ℝ) (T:ℝ),ENNReal.ofReal (Real.exp (-q*s))
      ∂pathMeasure (fun u => D u ω) ∂P).toReal
  have hLhs := (((hWv.const_mul (Real.exp (-q*(T:ℝ)))).sub ((hW x).comp ht)).add_const (V π.L)).sub_const (β*V π.R)
  have hRhs := hGO.add hCV
  have He : ∀ᶠ n : ℕ in atTop,
      Real.exp (-q*(T:ℝ))*(∫ ω,W (ε n) (Y (ω,(T:ℝ))) ∂P)-W (ε n) x+V π.L-β*V π.R =
        (∫ ω,∫ s in Ioc (0:ℝ) (T:ℝ),Real.exp (-q*s)*J (ε n) (Y (ω,s)) ∂volume ∂P)+
        (∫ ω,∫ s in Ioc (0:ℝ) (T:ℝ),K n ω s ∂μ ω ∂P) := by
    exact Eventually.of_forall (fun n => by simpa only [V,K,j,μ,hE] using (hFin n).2)
  have H := tendsto_nhds_unique (hLhs.congr' He) hRhs
  simpa only [V,add_zero] using H

-- Prove2me | solution 1 for Mata2024.Bridges.finitePositiveCorePackage
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:41:06.455933+00:00
-- url     : https://prove2.me/submissions/b2a64488-a595-4662-9e67-0b6e801977a3

import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_8d.hex_81.Thm_Noba2021_Bridges_finitePositiveActualLevyDecompositionWithChapterEight
import Theorems.hex_f7.hex_ce.Thm_Noba2021_Bridges_completedCoreWithUsualRiskWithChapterEight
import Theorems.hex_6e.hex_7e.Thm_Noba2021_Bridges_finitePositiveCoreIsUnboundedVariation
import Theorems.hex_a8.hex_a3.Thm_Noba2021_Bridges_finitePositiveMarkPaths
import Theorems.hex_d6.hex_3f.Thm_Noba2021_Bridges_exponentialArrivalIsDiffuse
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021 AvramDividend.Classical
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Noba2021.Model P F)
    (hV : ¬ Noba2021.BV M) (hfin : M.ν (Ioi 0)<⊤) (hpos : 0<M.ν (Ioi 0)) :
    let r := (M.ν (Ioi 0)).toReal
    ∃ (Λ Ξ : Type) (mΛ : MeasurableSpace Λ) (mΞ : MeasurableSpace Ξ),
      letI : MeasurableSpace Λ := mΛ
      letI : MeasurableSpace Ξ := mΞ
      ∃ (Q : Measure Λ) (R : Measure Ξ) (Y : ℝ≥0→Λ→ℝ) (J : ℝ≥0→Ξ→ℝ)
        (FQ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Λ Q)))
        (L : SpectrallyNegativeLevy Q.completion FQ) (T A : Ξ→ℝ) (μ : Measure ℝ),
        IsProbabilityMeasure Q ∧ IsProbabilityMeasure R ∧ IsProbabilityMeasure μ ∧
        (∀ t, Measurable (Y t)) ∧ (∀ t, Measurable (J t)) ∧
        (∀ᵐ ω ∂Q.completion, ∀ t,L.X t ω=Y t ω) ∧ ¬L.BoundedVariation ∧ Noba2018.Periodic.RiskModel L ∧
        P.map (fun ω t => M.X t ω)=(Q.prod R).map (fun p : Λ×Ξ => fun t => Y t p.1+J t p.2) ∧
        AEMeasurable T R ∧ AEMeasurable A R ∧
        R.map (fun w => (T w,A w))=(expMeasure r).prod μ ∧
        (∀ᵐ w ∂Q,IsCadlag (fun t => Y t w) ∧ Y 0 w=0) ∧
        ∀ᵐ p ∂Q.prod R, let s := (T p.2).toNNReal
          IsCadlag (fun t => Y t p.1) ∧ IsCadlag (fun t => Y t p.1+J t p.2) ∧
          Y 0 p.1+J 0 p.2=0 ∧ Y 0 p.1=0 ∧ 0<T p.2 ∧ A p.2=J s p.2 ∧ 0<A p.2 ∧
          (∀ t<s,J t p.2=0) ∧
          (∀ t l : ℝ, 0<t →
            Tendsto (fun u : ℝ => if u<0 then 0 else Y u.toNNReal p.1) (𝓝[<] t) (𝓝 l) →
              Y t.toNNReal p.1≤l) ∧
          Tendsto (fun u : ℝ => if u<0 then 0 else Y u.toNNReal p.1) (𝓝[<] (s:ℝ)) (𝓝 (Y s p.1)) := by
  dsimp only
  let lam := M.ν.restrict (Ioi 0)
  have hLam : lam univ=M.ν (Ioi 0) := Measure.restrict_apply_univ _
  let r : ℝ := (lam univ).toReal
  let μ : Measure ℝ := (lam univ)⁻¹ • lam
  have hr : 0 < r := ENNReal.toReal_pos (hLam ▸ hpos).ne' (hLam ▸ hfin).ne
  letI : IsProbabilityMeasure μ := ⟨by
    change (lam univ)⁻¹*lam univ=1
    exact ENNReal.inv_mul_cancel (hLam ▸ hpos).ne' (hLam ▸ hfin).ne⟩
  have HS := Noba2021.Bridges.finitePositiveActualLevyDecompositionWithChapterEight M hfin hpos
  obtain ⟨Λ,Ξ,mΛ,mΞ,Q,R,Y,J,S,hQ,hR,hY,hJ,hYm,hJm,hS,hσ,_,hChar,hLaw,hMark,hT,hA,hMarks⟩ := HS
  letI : MeasurableSpace Λ := mΛ
  letI : MeasurableSpace Ξ := mΞ
  letI : IsProbabilityMeasure Q := hQ
  letI : IsProbabilityMeasure R := hR
  let τ (w : Ξ) := firstAbove J 0 w
  let T (w : Ξ) : ℝ := NNReal.toReal (WithTop.untopD (0:ℝ≥0) (τ w))
  let A (w : Ξ) := J ((τ w).untopD 0) w
  have hm : ∀ᵐ w ∂ R, let s := (T w).toNNReal
      0 < T w ∧ A w=J s w ∧ 0 < A w ∧ (∀ t < s,J t w=0) := by
    filter_upwards [hMark] with w ⟨ht,hT,hA,hB⟩
    have hs : (T w).toNNReal=(τ w).untopD 0 := Real.toNNReal_coe
    refine ⟨hT,by rw [hs],hA,?_⟩
    intro t ht'
    apply hB t
    obtain ⟨z,hz⟩ := WithTop.ne_top_iff_exists.mp ht
    have he : (τ w).untopD 0=z := by change (firstAbove J 0 w).untopD 0=z; rw [← hz,WithTop.untopD_coe]
    rw [hs,he] at ht'
    rw [← hz,WithTop.coe_lt_coe]
    exact ht'
  obtain ⟨hneg,hVU⟩ := Noba2021.Bridges.finitePositiveCoreIsUnboundedVariation M hV hfin S hS hσ
  obtain ⟨FQ,L,hN,_,_,_,hBV,hRisk,_⟩ :=
    Noba2021.Bridges.completedCoreWithUsualRiskWithChapterEight Q Y hY hYm S hneg hVU hChar
  letI : IsProbabilityMeasure Q.completion := ⟨by change Q univ=1; exact measure_univ⟩
  letI : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  letI : NullSingletonClass (expMeasure r) := Noba2021.Bridges.exponentialArrivalIsDiffuse r
  let Yp (w : Λ) (t : ℝ≥0) := Y t w
  let Jp (w : Ξ) (t : ℝ≥0) := J t w
  have hP := Noba2021.Bridges.finitePositiveMarkPaths Q R (expMeasure r) μ Yp Jp T A
    (measurable_pi_lambda _ hYm) hY hJ hT hA hMarks hm FQ L hN
  have H := hP.mono (fun p hp => by
    rcases hp with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
    exact And.intro h1 (And.intro h2 (And.intro h3 (And.intro (congrFun hY.start_zero p.1)
      (And.intro h4 (And.intro h5 (And.intro h6 (And.intro h7 (And.intro h8 h9)))))))))
  exact ⟨Λ,Ξ,mΛ,mΞ,Q,R,Y,J,FQ,L,T,A,μ,hQ,hR,inferInstance,hYm,hJm,hN,hBV,hRisk,hLaw,hT,hA,
    by simpa only [←hLam] using hMarks,hY.cadlag_ae.mono (fun w h => ⟨h,congrFun hY.start_zero w⟩),H⟩

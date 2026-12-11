-- Prove2me | solution 1 for Mata2024.Bridges.finiteBarrierSmoothedActualLedgerFromUnitMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:52:45.243236+00:00
-- url     : https://prove2.me/submissions/c43017fe-44b2-42f3-814b-95320312bfea

import Theorems.hex_06.hex_88.Thm_Mata2024_Bridges_finiteControlledGeneratorLedgerFromUnitMoment
import Theorems.hex_0b.hex_ec.Thm_Mata2024_Bridges_smoothControlledGeneratorApproximationFromUnitMoment
import Theorems.hex_b0.hex_58.Thm_Mata2024_Bridges_barrierSmoothedGridCashCorrectionLimitFromUnitMoment
import Theorems.hex_de.hex_f1.Thm_Noba2021_Bridges_cadlagPathClampAtZero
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
    (w : ℝ → ℝ) (hw : Slopes w β) (hLip : LipschitzWith ⟨β,zero_le_one.trans hβ⟩ w)
    (hD : ContDiff ℝ 3 w) (a : ℝ) (hab : a<(b:ℝ)) (hAff : ∀ z ≥ a,w z=w a+(z-a))
    (B₂ B₃ : ℝ) (h₂ : 0 ≤ B₂) (h₃ : 0 ≤ B₃)
    (hb₂ : ∀ t, |iteratedDeriv 2 w t| ≤ B₂) (hb₃ : ∀ t, |iteratedDeriv 3 w t| ≤ B₃)
    (Y : Ω×ℝ → ℝ) (A B : Ω → StieltjesFunction ℝ)
    (hPath : ∀ᵐ ω ∂P,
      (∀ t : ℝ≥0, A ω t=π.L t ω ∧ B ω t=π.R t ω ∧ Y (ω,(t:ℝ))=reserve M x π t ω) ∧
      (A ω).measure=pathMeasure (fun t => π.L t ω) ∧
      (B ω).measure=pathMeasure (fun t => π.R t ω) ∧
      (A ω).measure ⟂ₘ (B ω).measure ∧
      (∀ᵐ s ∂(A ω).measure,Y (ω,s)=(b:ℝ)) ∧
      (∀ᵐ s ∂(B ω).measure,Y (ω,s)=0) ∧
      (∀ t, ContinuousWithinAt (fun s => Y (ω,s)) (Ici t) t) ∧
      (∀ t, ∃ l : ℝ,Tendsto (fun s => Y (ω,s)) (𝓝[<] t) (𝓝 l)) ∧
      π.L 0 ω=0 ∧ π.R 0 ω=0 ∧ Y (ω,0)=x) :
    let V (D : ℝ≥0 → Ω → ℝ) := (∫⁻ ω,
      ∫⁻ s in Icc (0:ℝ) (T:ℝ),ENNReal.ofReal (Real.exp (-q*s))
        ∂pathMeasure (fun u => D u ω) ∂P).toReal
    let j (ω : Ω) (s : ℝ) := B ω s-Function.leftLim (B ω) s
    let K (ω : Ω) (s : ℝ) :=
      Real.exp (-q*s)*((if j ω s=0 then deriv w 0 else (w 0-w (-j ω s))/j ω s)-β)
    let g (t : ℝ) := generator M w (deriv w) (iteratedDeriv 2 w) t-q*w t
    AEStronglyMeasurable (fun ω => ∫ s in Ioc (0:ℝ) (T:ℝ),K ω s ∂(B ω).measure) P ∧
    Real.exp (-q*(T:ℝ))*(∫ ω,w (Y (ω,(T:ℝ))) ∂P)-w x+V π.L-β*V π.R =
      (∫ ω, ∫ s in Ioc (0:ℝ) (T:ℝ),Real.exp (-q*s)*g (Y (ω,s)) ∂volume ∂P)+
      (∫ ω, ∫ s in Ioc (0:ℝ) (T:ℝ),K ω s ∂(B ω).measure ∂P) := by
  dsimp only
  let L : ℝ≥0 := ⟨β,zero_le_one.trans hβ⟩
  let g (t : ℝ) := generator M w (deriv w) (iteratedDeriv 2 w) t-q*w t
  let j (ω : Ω) (s : ℝ) := B ω s-Function.leftLim (B ω) s
  let K (ω : Ω) (s : ℝ) :=
    Real.exp (-q*s)*((if j ω s=0 then deriv w 0 else (w 0-w (-j ω s))/j ω s)-β)
  let C := ∫ ω, ∫ s in Ioc (0:ℝ) (T:ℝ),K ω s ∂(B ω).measure ∂P
  obtain ⟨hg,E,hE,hEt,hApprox⟩ :=
    Mata2024.Bridges.smoothControlledGeneratorApproximationFromUnitMoment M hM hBig w L hLip hD B₂ B₃ h₂ h₃ hb₂ hb₃ q b hq.le
  have hw' (x : ℝ) : HasDerivAt w (deriv w x) x :=
    (hD.differentiable (by norm_num) x).hasDerivAt
  have hC := Mata2024.Bridges.barrierSmoothedGridCashCorrectionLimitFromUnitMoment M hM q x β hq.le hβ π hπ b a hab T hT
    w (deriv w) hw hLip (hD.continuous_deriv (by norm_num)) hw' hAff Y A B
    (hPath.mono (fun ω ho => ⟨ho.1,ho.2.1,ho.2.2.1,ho.2.2.2.1,
      ho.2.2.2.2.1,ho.2.2.2.2.2.1,ho.2.2.2.2.2.2.1⟩))
  have hL : ∀ᵐ ω ∂P, Monotone (fun t => π.L t ω) ∧ 0≤π.L 0 ω ∧
      ∀ t, ContinuousWithinAt (fun s => π.L s ω) (Ici t) t :=
    hπ.1.2.2.mono (fun ω ho => ⟨ho.1,ho.2.2.1,ho.2.2.2.2.1⟩)
  have hR : ∀ᵐ ω ∂P, Monotone (fun t => π.R t ω) ∧ 0≤π.R 0 ω ∧
      ∀ t, ContinuousWithinAt (fun s => π.R s ω) (Ici t) t :=
    hπ.1.2.2.mono (fun ω ho => ⟨ho.2.1,ho.2.2.2.1,ho.2.2.2.2.2⟩)
  have hPath' : ∀ᵐ ω ∂P,
      let Z (t : ℝ) := reserve M x π (Real.toNNReal t) ω
      (∀ s, ContinuousWithinAt Z (Ici s) s) ∧
      (∀ s,∃ l : ℝ,Tendsto Z (𝓝[<] s) (𝓝 l)) := by
    filter_upwards [hPath] with ω ho
    have H := Noba2021.Bridges.cadlagPathClampAtZero (fun t => Y (ω,t))
      ho.2.2.2.2.2.2.1 ho.2.2.2.2.2.2.2.1
    have hR (t : ℝ) : (Real.toNNReal t:ℝ)=max t 0 := by
      by_cases h : 0 ≤ t
      · rw [Real.coe_toNNReal _ h,max_eq_left h]
      · rw [Real.toNNReal_of_nonpos (le_of_not_ge h),NNReal.coe_zero,max_eq_right (le_of_not_ge h)]
    have he (t : ℝ) : Y (ω,max t 0)=reserve M x π (Real.toNNReal t) ω := by
      rw [← hR]
      exact (ho.1 _).2.2
    simpa only [he] using H
  have H := Mata2024.Bridges.finiteControlledGeneratorLedgerFromUnitMoment M hM q x β hq.le π hπ
    w g L hLip hg b T hT hA hL hR hPath' E hE hEt hApprox C hC.2
  have hL₀ : (∫ ω,π.L 0 ω ∂P)=0 :=
    (integral_congr_ae (hPath.mono (fun _ ho => ho.2.2.2.2.2.2.2.2.1))).trans (by simp)
  have hR₀ : (∫ ω,π.R 0 ω ∂P)=0 :=
    (integral_congr_ae (hPath.mono (fun _ ho => ho.2.2.2.2.2.2.2.2.2.1))).trans (by simp)
  have hY₀ : (∫ ω,w (reserve M x π 0 ω) ∂P)=w x := by
    have h := hPath.mono (fun ω ho => congrArg w (((ho.1 0).2.2.symm).trans ho.2.2.2.2.2.2.2.2.2.2))
    rw [integral_congr_ae h,integral_const,probReal_univ,one_smul]
  have hYT : (∫ ω,w (reserve M x π T ω) ∂P)=∫ ω,w (Y (ω,(T:ℝ))) ∂P :=
    integral_congr_ae (hPath.mono (fun ω ho => congrArg w (ho.1 T).2.2.symm))
  have hYJ :
      (∫ ω,∫ s in Ioc (0:ℝ) (T:ℝ),Real.exp (-q*s)*g (reserve M x π s.toNNReal ω) ∂volume ∂P)=
        ∫ ω,∫ s in Ioc (0:ℝ) (T:ℝ),Real.exp (-q*s)*g (Y (ω,s)) ∂volume ∂P := by
    apply integral_congr_ae
    filter_upwards [hPath] with ω ho
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioc] with s hs
    have H := (ho.1 s.toNNReal).2.2
    rw [Real.coe_toNNReal _ hs.1.le] at H
    rw [H]
  refine ⟨hC.1,?_⟩
  simpa only [C,K,j,g,hL₀,hR₀,hY₀,hYT,hYJ,sub_zero,add_sub_assoc] using H

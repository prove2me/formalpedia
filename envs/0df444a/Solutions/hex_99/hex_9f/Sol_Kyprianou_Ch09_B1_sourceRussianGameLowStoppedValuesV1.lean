-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianGameLowStoppedValuesV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T05:52:51.972194+00:00
-- url     : https://prove2.me/submissions/25f6e90c-65eb-4e85-aa2e-1d0cb8f83e50

import Definitions.hex_78.hex_2c.Def_Kyprianou_Ch09_SourceReflected
import Theorems.hex_ba.hex_be.Thm_Kyprianou_Ch09_B1_sourceBVGoodPathsV1
import Theorems.hex_93.hex_40.Thm_Kyprianou_Ch09_B1_sourceRussianScaleZBasicV1
import Theorems.hex_45.hex_51.Thm_Kyprianou_Ch09_B1_sourceRussianStoppedStateLawV1
import Theorems.hex_cb.hex_4a.Thm_Kyprianou_Ch09_B1_sourceRussianNoPriorRewardV1
import Theorems.hex_f6.hex_d1.Thm_Kyprianou_Ch09_B1_sourceRussianGameGenericStoppedKernelFactorV1
import Theorems.hex_b9.hex_28.Thm_Kyprianou_Ch09_B1_sourceRussianGameArbitraryTailExpectationV1
import Theorems.hex_bc.hex_98.Thm_Kyprianou_Ch09_B1_sourceRussianGameCorrectionBoundV1
import Theorems.hex_11.hex_af.Thm_Kyprianou_Ch09_B1_sourceRussianGameCorrectionAlgebraV1
import Theorems.hex_45.hex_e4.Thm_Kyprianou_Ch09_B1_sourceRussianGameLowCorrectionSplitV1
import Mathlib.Probability.Distributions.Exponential
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology
open Kyprianou.Ch09.B1

/-- Original-P low-penalty candidate inequalities before the holder threshold
or before a frozen-maximum writer threshold. All times in the source
Wiener-Hopf and Esscher identities are sampled from the original process. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ) (S : ℝ≥0 → Ω → ℝ)
    (J : Measure ℝ) (q x z φ c : ℝ) (W : ℝ → ℝ)
    (hX : SourceModel P X F) (hBV : IsBVNegativeLevy P X ψ d S J)
    (hq : 0 < q) (hx : 0 ≤ x) (hφ : 1 < φ) (hc : 0 ≤ c) (hW : IsScale ψ q W)
    (H : (ℝ × (ℝ≥0 → ℝ)) × ℝ → ℝ≥0∞) (hHm : Measurable H)
    (hH : ∀ (f : ℝ≥0 → ℝ), f 0 = 0 →
      (∀ t, ContinuousWithinAt f (Ici t) t) →
      (∀ t, BddAbove (f '' Icc 0 t)) →
      ∀ (a t : ℝ),
        let u := Real.toNNReal t
        let M := max a (sSup (f '' Icc 0 u))
        H ((a,f),t) = if z < M - f u then ENNReal.ofReal (Real.exp M) else 0)
    (hτs : AdmissibleFiniteStop P F (firstStrictReflectedAbove X x z)) :
    let v := fun a => Real.exp a * scaleZ q W (z-a)
    let u := fun a => v a + Real.exp ((1-φ)*a)*c
    (∀ a ≥ 0, (∫⁻ f, ∫⁻ t, H ((a,f),t) ∂expMeasure q ∂(P.map (fun w s => X s w))) =
      ENNReal.ofReal (u a)) →
    ∀ τ, AdmissibleFiniteStop P F τ →
      let T := fun w => (τ w).untopD (0 : ℝ≥0)
      let M := fun w => max x (pathSupAt X (↑(T w) : WithTop ℝ≥0) w)
      let C := fun w => Real.exp (-q * (T w : ℝ) + X (T w) w) * v (M w - X (T w) w)
      let B := fun w => Real.exp (φ * X (T w) w - q * (T w : ℝ))
      Integrable B P → (∫ w, B w ∂P) = 1 →
      Integrable C P ∧
      ((∀ᵐ w ∂P, τ w ≤ firstStrictReflectedAbove X x z w) → v x ≤ ∫ w, C w ∂P) ∧
      ((M =ᵐ[P] (fun _ => x)) → (∫ w, C w ∂P) ≤ v x) := by
  intro v u hFresh τ hτ T M C B hBi hBE
  let τs := firstStrictReflectedAbove X x z
  let K := fun w t => H ((x,fun s => X s w),t)
  obtain ⟨hXm,hGood⟩ := sourceBVGoodPathsV1 P F X ψ d S J hX hBV
  obtain ⟨hZc,_,hZp⟩ := sourceRussianScaleZBasicV1 q W hq.le hW.2.2.1 hW.2.1
  have hv (a : ℝ) : 0 ≤ v a := mul_nonneg (Real.exp_nonneg _) (zero_le_one.trans (hZp _))
  have hu (a : ℝ) : 0 ≤ u a := add_nonneg (hv a) (mul_nonneg (Real.exp_nonneg _) hc)
  have hUc : Continuous u := by dsimp [u,v]; fun_prop
  let U := fun (ρ : Ω → WithTop ℝ≥0) w =>
    let A := (ρ w).untopD (0 : ℝ≥0)
    let Z := max x (pathSupAt X (↑A : WithTop ℝ≥0) w) - X A w
    Real.exp (-q * (A : ℝ) + X A w) * u Z
  have hCase (ρ : Ω → WithTop ℝ≥0) (hr : AdmissibleFiniteStop P F ρ) := by
    obtain ⟨hU,hV,hLaw⟩ := sourceRussianStoppedStateLawV1 P F X ψ d S J x hx hX hBV ρ hr
    exact sourceRussianGameGenericStoppedKernelFactorV1 P X ρ q x z u hq hUc hXm hGood H hHm hH
      hU hV hLaw hFresh
  haveI : IsProbabilityMeasure (expMeasure q) := isProbabilityMeasure_expMeasure hq
  have hL : Measurable (fun f => ∫⁻ t, H ((x,f),t) ∂expMeasure q) :=
    (hHm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).lintegral_prod_right'
  have hFull : (∫⁻ w, ∫⁻ t, K w t ∂expMeasure q ∂P) = ENNReal.ofReal (u x) := by
    have he := hFresh x hx
    rw [lintegral_map hL (measurable_pi_lambda _ hXm)] at he
    exact he
  have hBefore : ∀ᵐ w ∂P,
      (∫⁻ t in Ioi ((τs w).untopD (0 : ℝ≥0)).val, K w t ∂expMeasure q) =
        ∫⁻ t, K w t ∂expMeasure q := by
    filter_upwards [hτs.2,hGood] with w hw hg
    let A := (τs w).untopD 0
    have he : τs w = (A : WithTop ℝ≥0) := by
      change τs w = (↑((τs w).untopD (0 : ℝ≥0)) : WithTop ℝ≥0)
      lift τs w to ℝ≥0 using hw with n
      rfl
    exact sourceRussianNoPriorRewardV1 X w q x z hq A he (K w)
      (fun t _ => hH (fun s => X s w) hg.1 hg.2.1 hg.2.2 x t)
  obtain ⟨hU,hUs,hUe⟩ := sourceRussianGameArbitraryTailExpectationV1 P F (expMeasure q)
    K τs hτs (u x) (hu x) U (fun ρ _ => ae_of_all P (fun _ => mul_nonneg (Real.exp_nonneg _) (hu _)))
    hCase hFull hBefore τ hτ
  have hMm : Measurable M :=
    (sourceRussianStoppedStateLawV1 P F X ψ d S J x hx hX hBV τ hτ).1.snd.snd
  let R := fun w => B w * Real.exp ((1-φ)*M w)
  obtain ⟨hR,hRu,hRe⟩ := sourceRussianGameCorrectionBoundV1 P B M x φ hφ.le hBi
    (ae_of_all P (fun _ => Real.exp_nonneg _)) hMm.aemeasurable
    (ae_of_all P (fun _ => le_max_left _ _)) hBE
  have hSplit (w : Ω) : U τ w = C w + c*R w := by
    change Real.exp (-q*(T w : ℝ) + X (T w) w) * u (M w - X (T w) w) = _
    unfold u C R B
    rw [mul_add, ← mul_assoc, ← mul_assoc, sourceRussianGameCorrectionAlgebraV1]
    ring
  have hCi : Integrable C P := by
    apply (hU.sub (hR.const_mul c)).congr
    filter_upwards with w
    change U τ w - c*R w = C w
    rw [hSplit]
    ring
  have he : (∫ w, U τ w ∂P) = ∫ w, (C w+c*R w) ∂P := integral_congr_ae (ae_of_all P hSplit)
  obtain ⟨hLo,hHi⟩ := sourceRussianGameLowCorrectionSplitV1 P C R (v x) c
    (Real.exp ((1-φ)*x)) hc hCi hR
  refine ⟨hCi, (fun ht => hLo ?_ hRu), (fun hm => hHi ?_ (hRe hm))⟩
  · rw [← he, hUe ht]
    dsimp [u]
    ring
  · rw [← he]
    calc
      _ ≤ u x := hUs
      _ = _ := by dsimp [u]; ring

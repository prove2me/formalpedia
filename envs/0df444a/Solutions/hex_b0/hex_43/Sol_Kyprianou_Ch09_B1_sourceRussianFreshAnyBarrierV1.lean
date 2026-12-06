-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianFreshAnyBarrierV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T05:24:17.976261+00:00
-- url     : https://prove2.me/submissions/21d287b9-f401-48c9-863f-80e3737c3115

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Definitions.hex_78.hex_2c.Def_Kyprianou_Ch09_SourceReflected
import Theorems.hex_db.hex_0c.Thm_Kyprianou_Ch09_B1_sourceRussianWHInputsV1
import Theorems.hex_4b.hex_1a.Thm_Kyprianou_Ch09_B1_sourceRussianWHAnyBarrierV1
import Theorems.hex_a0.hex_f0.Thm_Kyprianou_Ch09_B1_sourceRussianBorelKernelMeanV1
import Theorems.hex_93.hex_40.Thm_Kyprianou_Ch09_B1_sourceRussianScaleZBasicV1
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB Kyprianou.Ch09.B1

/-- The fresh path kernel computed from the original exponential-clock
Wiener–Hopf laws of the actual Chapter 8 process. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (q z : ℝ) (W : ℝ → ℝ) (V : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hV : HasSourceScaleFamily ψ V) (hVq : V q = W) (hq : 0 < q)
    (hφ : 1 < Phi ψ q)
    (hW : IsScale ψ q W) (hGap : q * W z ≤ scaleZ q W z)
    (hX : ∀ t, Measurable (D.X t))
    (hGood : ∀ᵐ w ∂P, D.X 0 w = 0 ∧ (∀ t, ContinuousWithinAt (fun s => D.X s w) (Ici t) t) ∧
      (∀ t, BddAbove ((fun s => D.X s w) '' Icc 0 t)))
    (H : (ℝ × (ℝ≥0 → ℝ)) × ℝ → ℝ≥0∞) (hHm : Measurable H)
    (hH : ∀ (f : ℝ≥0 → ℝ), f 0 = 0 →
      (∀ t, ContinuousWithinAt f (Ici t) t) →
      (∀ t, BddAbove (f '' Icc 0 t)) →
      ∀ (a t : ℝ),
        let u := Real.toNNReal t
        let M := max a (sSup (f '' Icc 0 u))
        H ((a,f),t) = if z < M - f u then ENNReal.ofReal (Real.exp M) else 0) :
    ∀ a ≥ 0,
      (∫⁻ f, ∫⁻ t, H ((a,f),t) ∂expMeasure q ∂(P.map (fun w s => D.X s w))) =
        ENNReal.ofReal (Real.exp a * scaleZ q W (z-a) +
          Real.exp ((1-Phi ψ q)*a) * ((scaleZ q W z - q*W z)/(Phi ψ q-1))) := by
  let M := P.prod (expMeasure q)
  haveI : IsProbabilityMeasure (expMeasure q) := isProbabilityMeasure_expMeasure hq
  let S : Ω × ℝ → ℝ := fun u => pathSupAt D.X (↑u.2.toNNReal : WithTop ℝ≥0) u.1
  let J : Ω × ℝ → ℝ := fun u => S u - D.X u.2.toNNReal u.1
  obtain ⟨hSm,hJm,hInd,hSLaw,hJ0,hJCDF⟩ :=
    sourceRussianWHInputsV1 P D ψ q W V hψ hV hVq hq (zero_lt_one.trans hφ)
      (hGood.mono (fun _ h => h.2.2))
  obtain ⟨hZC, _, hZpos⟩ := sourceRussianScaleZBasicV1 q W hq.le hW.2.2.1 hW.2.1
  let v := fun a => Real.exp a * scaleZ q W (z-a) +
    Real.exp ((1-Phi ψ q)*a) * ((scaleZ q W z - q*W z)/(Phi ψ q-1))
  have hv : ∀ a ≥ 0, 0 < v a := by
    intro a _
    exact add_pos_of_pos_of_nonneg (mul_pos (Real.exp_pos _) (zero_lt_one.trans_le (hZpos _)))
      (mul_nonneg (Real.exp_nonneg _) (div_nonneg (sub_nonneg.mpr hGap) (sub_nonneg.mpr hφ.le)))
  apply sourceRussianBorelKernelMeanV1 P (expMeasure q) D.X hX hGood H hHm z hH v hv
  intro a ha
  have hMean := sourceRussianWHAnyBarrierV1 M S J a z q (Phi ψ q) W hSm hJm hInd ha hφ
    hSLaw hJ0 hW.1 hW.2.2.1 hZC hJCDF
  have hSet (t : ℝ≥0) :
      {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} = Icc 0 t := by
    ext s
    exact ⟨fun h => ⟨bot_le,WithTop.coe_le_coe.mp h⟩, fun h => WithTop.coe_le_coe.mpr h.2⟩
  convert hMean using 1
  apply integral_congr_ae
  filter_upwards with u
  have hS : S u = sSup ((fun s => D.X s u.1) '' Icc 0 u.2.toNNReal) :=
    congrArg (fun A : Set ℝ≥0 => sSup ((fun s => D.X s u.1) '' A)) (hSet u.2.toNNReal)
  have hCond : J u + (max a (S u) - S u) =
      max a (sSup ((fun s => D.X s u.1) '' Icc 0 u.2.toNNReal)) - D.X u.2.toNNReal u.1 := by
    change S u - D.X u.2.toNNReal u.1 + (max a (S u) - S u) = _
    rw [hS]
    ring
  let G := fun s c : ℝ => if z < c then Real.exp (max a s) else 0
  change G _ _ = G (S u) (J u + (max a (S u) - S u))
  exact (congrArg₂ G hS hCond).symm

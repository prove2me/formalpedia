-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45KLSCanonicalStrictCutoffSourceLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T10:03:51.197095+00:00
-- url     : https://prove2.me/submissions/b257d1ea-38cf-4dcb-ac62-a10b1302912a

import Theorems.hex_d2.hex_26.Thm_Kyprianou_Ch04_poissonZeroTimeSliceV1
import Theorems.hex_23.hex_dd.Thm_Kyprianou_Ch04_exercise45ActualSmallBandFullLimitV1
import Theorems.hex_35.hex_3f.Thm_Kyprianou_Ch04_exercise45KLSBandCutoffLeftAEV1
import Theorems.hex_47.hex_ae.Thm_Kyprianou_Ch04_exercise45ClosedLimitTransferV1
import Theorems.hex_51.hex_ae.Thm_Kyprianou_Ch04_zeroTimeRestrictionIccIocV1
import Mathlib
import Definitions.hex_32.hex_aa.Def_Kyprianou_Ch04_Exercise4_5CertificationV3
import Definitions.hex_fe.hex_7b.Def_Kyprianou_Ch02_CompensatedSmallJumpBand
import Definitions.hex_b1.hex_ec.Def_Kyprianou_Ch02_LargeJumpProcess
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson
open scoped NNReal ENNReal Classical
set_option autoImplicit false

open Function

open Kyprianou.Ch04
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν] (hν : IsLevyMeasure ν)
    (N : PoissonRandomMeasure.{0,0,0} P ν) (b : ℝ) (T : NNReal)
    (Z : NNReal → Ω → ℝ) (hZ : IsLevyProcess Z P)
    (e : ℕ → ℝ) (he : ∀ n, 0 < e n ∧ e n < 1)
    (he0 : Tendsto e atTop (nhds 0))
    (hU : ∀ᵐ w ∂P, ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ s : NNReal, s ≤ T + 1 →
        |b * (s : ℝ) + Kyprianou.largeJumpProcess P ν N s w +
          Kyprianou.compensatedSmallJumpBand P ν N (e n) s w - Z s w| < δ) :
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧
      Tendsto r atTop (nhdsWithin (0 : ℝ) (Ioi 0)) ∧
      ∀ᵐ w ∂P,
        Tendsto (fun n => b * (T : ℝ) +
          (∫ z in Ioc (0 : ℝ) (T : ℝ) ×ˢ {x : ℝ | 1 ≤ |x|}, z.2 ∂(N.N w)) +
          (∫ z in Ioc (0 : ℝ) (T : ℝ) ×ˢ {x : ℝ | r n < |x| ∧ |x| < 1}, z.2 ∂(N.N w)) -
          (T : ℝ) * ∫ x in {x : ℝ | r n < |x| ∧ |x| < 1}, x ∂ν)
          atTop (nhds (Z T w)) := by
  have hzero := (poissonZeroTimeSliceV1 P ν N).2
  obtain ⟨M,hM⟩ := exercise45ActualSmallBandFullLimitV1 P ν hν N hzero
  have hleft := exercise45KLSBandCutoffLeftAEV1 P ν hν N hzero T
  have he' : Tendsto e atTop (nhdsWithin (0 : ℝ) (Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨he0,Eventually.of_forall fun n => (he n).1⟩
  refine ⟨e,fun n => (he n).1,he',?_⟩
  filter_upwards [hM,hleft,hU,hzero] with w hm hl hu hz
  let A (r : ℝ) := (∫ z in Icc (0:ℝ) (T:ℝ) ×ˢ {x : ℝ | r < |x| ∧ |x| < 1},
    z.2 ∂(N.N w)) - (T:ℝ)*∫ x in {x : ℝ | r < |x| ∧ |x| < 1}, x ∂ν
  let G (r : ℝ) := Kyprianou.compensatedSmallJumpBand P ν N r T w
  let bL := b * (T:ℝ) + Kyprianou.largeJumpProcess P ν N T w
  have hA : Tendsto A (nhdsWithin 0 (Ioi 0)) (nhds (M T w)) := (hm T).2
  have hG : Tendsto G (nhdsWithin 0 (Ioi 0)) (nhds (M T w)) :=
    exercise45ClosedLimitTransferV1 A G (M T w) hA
      (fun a ha ha1 => hl a ha ha1 T le_rfl)
  have hclosed : Tendsto (fun n => bL + G (e n)) atTop (nhds (Z T w)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨n₀,hn⟩ := hu δ hδ
    exact ⟨n₀,fun n hn₀ => by
      rw [Real.dist_eq]
      exact hn n hn₀ T (le_add_of_nonneg_right zero_le_one)⟩
  have hEq : bL + M T w = Z T w := tendsto_nhds_unique
    (tendsto_const_nhds.add (hG.comp he')) hclosed
  have h : Tendsto (fun n => bL + A (e n)) atTop (nhds (bL + M T w)) :=
    tendsto_const_nhds.add (hA.comp he')
  rw [hEq] at h
  apply h.congr
  intro n
  dsimp [bL,A,Kyprianou.largeJumpProcess]
  rw [zeroTimeRestrictionIccIocV1 (N.N w) hz]
  ring

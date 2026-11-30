-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.positiveInfiniteMeanIIDStrongLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:01:47.330545+00:00
-- url     : https://prove2.me/submissions/62369087-3dcf-4b4a-92bf-9d288013a207

import Theorems.hex_06.hex_10.Thm_Kyprianou_Ch07_Bridges_unboundedPositiveTruncatedMeans
import Theorems.hex_38.hex_87.Thm_Kyprianou_Ch01_iidRealMarkStrongLawBridge
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (D : Nat → Omega → Real) (hm : ∀ n, Measurable (D n))
    (hI : iIndepFun D P) (hId : ∀ n, IdentDistrib (D n) (D 0) P P)
    (hPos : (∫⁻ w, ENNReal.ofReal (D 0 w) ∂P) = ⊤)
    (hNeg : (∫⁻ w, ENNReal.ofReal (-D 0 w) ∂P) < ⊤) :
    ∀ᵐ w ∂P, Tendsto (fun n : Nat => (n : Real)⁻¹ *
      ∑ i ∈ Finset.range n, D i w) atTop atTop := by
  let neg : Omega → Real := fun w => max (-D 0 w) 0
  have hmN : Measurable neg := (hm 0).neg.max measurable_const
  have hiN : Integrable neg P := by
    refine ⟨hmN.aestronglyMeasurable, ?_⟩
    have hn : ∀ᵐ w ∂P, 0 ≤ neg w := Eventually.of_forall fun w => le_max_right _ _
    rw [hasFiniteIntegral_iff_ofReal hn]
    convert hNeg using 1
    apply lintegral_congr
    intro w
    dsimp [neg]
    by_cases h : 0 ≤ -D 0 w
    · rw [max_eq_left h]
    · rw [max_eq_right (le_of_not_ge h), ENNReal.ofReal_zero,
        ENNReal.ofReal_eq_zero.mpr (le_of_not_ge h)]
  obtain ⟨hi,hlarge⟩ :=
    Kyprianou.Ch07.Bridges.unboundedPositiveTruncatedMeans P (D 0) (hm 0) hPos
  let F (k : Nat) (x : Real) := min (max x 0) (k : Real) - max (-x) 0
  have hF (k : Nat) : Measurable (F k) :=
    ((measurable_id.max measurable_const).min measurable_const).sub
      (measurable_id.neg.max measurable_const)
  have hFin (k : Nat) : Integrable (F k ∘ D 0) P := (hi k).sub hiN
  have hLe (k : Nat) (x : Real) : F k x ≤ x := by
    dsimp [F]
    by_cases hx : 0 ≤ x
    · rw [max_eq_left hx, max_eq_right (by linarith : -x ≤ 0), sub_zero]
      exact min_le_left _ _
    · rw [max_eq_right (le_of_not_ge hx), max_eq_left (by linarith : 0 ≤ -x),
        min_eq_left (Nat.cast_nonneg k)]
      linarith
  have hS : ∀ k : Nat, ∀ᵐ w ∂P,
      Tendsto (fun n : Nat => (n : Real)⁻¹ *
        ∑ i ∈ Finset.range n, F k (D i w)) atTop (nhds (∫ w, F k (D 0 w) ∂P)) := by
    intro k
    exact Kyprianou.Ch01.iidRealMarkStrongLawBridge P (fun i => F k ∘ D i)
      (hFin k) (hI.comp (fun _ => F k) (fun _ => hF k))
      (fun n => (hId n).comp (hF k))
  rw [← ae_all_iff] at hS
  filter_upwards [hS] with w hw
  apply tendsto_atTop.2
  intro B
  obtain ⟨k,hk⟩ := hlarge (B + ∫ w, neg w ∂P)
  have hE : B < ∫ w, F k (D 0 w) ∂P := by
    change B < ∫ w, min (max (D 0 w) 0) (k : Real) - neg w ∂P
    rw [integral_sub (hi k) hiN]
    linarith
  filter_upwards [(tendsto_order.1 (hw k)).1 B hE] with n hn
  apply hn.le.trans
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hLe k (D i w))
    (inv_nonneg.mpr (Nat.cast_nonneg _))

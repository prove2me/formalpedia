-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sourceSupremumPotentialRightScaleDerivativeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:52:19.395756+00:00
-- url     : https://prove2.me/submissions/98366151-3692-4daa-a096-a606161f53cf

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_4c.hex_c4.Thm_Kyprianou_Ch08_StageB_source_result8_2_v2
import Mathlib.Analysis.Calculus.TangentCone.Real

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem solution
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W) (q a : ℝ) (hq : 0 ≤ q) (ha : 0 < a) :
    HasDerivWithinAt (W q) (derivWithin (W q) (Ici a) a) (Ici a) a ∧
    0 < W q a ∧
    0 ≤ derivWithin (W q) (Ici a) a ∧
    (0 < q → 0 < derivWithin (W q) (Ici a) a) ∧
    (derivWithin (W q) (Ici a) a = 0 →
      q = 0 ∧ Phi ψ q = 0 ∧
      ∀ b c : ℝ, a < b → b ≤ c → W q b = W q c) := by
  let φ := Phi ψ q
  let da := derivWithin (W q) (Ici a) a
  obtain ⟨n,hlaw,hscale,hD,_⟩ := source_result8_2_v2 Ω P D ψ W hψ hW q hq
  obtain ⟨dl,dr,_,hR,_,hr,_⟩ := hD a ha
  have hEq : da = dr := hR.derivWithin (uniqueDiffWithinAt_Ici a)
  have hWpos := hscale.1 a ha
  have hφ0 : 0 ≤ φ := (hW q hq).1.2.1.1
  have hφq : 0 < q → 0 < φ := by
    intro hq'
    have hψ0 : ψ 0 = 0 := by
      have h := (hψ 0 1 le_rfl (by norm_num)).2
      change ψ 0 = Real.log (∫ ω, Real.exp (0 * D.X 1 ω) ∂P) / ((1 : ℝ≥0) : ℝ) at h
      simpa [measureReal_def, integral_const] using h
    by_contra! hp
    have he : Phi ψ q = 0 := le_antisymm hp hφ0
    have hV := (hW q hq).1.2.1.2
    rw [he,hψ0] at hV
    exact hq'.ne hV
  change HasDerivWithinAt (W q) da (Ici a) a ∧ 0 < W q a ∧ 0 ≤ da ∧
    (0 < q → 0 < da) ∧ (da = 0 → _)
  refine ⟨hEq.symm ▸ hR,hWpos,?_,?_,?_⟩
  · rw [hEq,hr]
    exact mul_nonneg (add_nonneg hφ0 ENNReal.toReal_nonneg) hWpos.le
  · intro hp
    rw [hEq,hr]
    exact mul_pos (add_pos_of_pos_of_nonneg (hφq hp) ENNReal.toReal_nonneg) hWpos
  · intro hd
    have hfin : n (Ioi a) ≠ ⊤ :=
      ne_of_lt <| (measure_mono Ioi_subset_Ici_self).trans_lt (hlaw.2 1 a (by norm_num) ha).1
    have hz : Phi ψ q + (n (Ioi a)).toReal = 0 := by
      rw [hEq, hr] at hd
      exact (mul_eq_zero.mp hd).resolve_right hWpos.ne'
    have hφz : Phi ψ q = 0 := le_antisymm
      (by rw [← hz]; exact le_add_of_nonneg_right ENNReal.toReal_nonneg) hφ0
    have hnz : n (Ioi a) = 0 := by
      rw [hφz,zero_add] at hz
      exact ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right hfin
    have hqz : q = 0 := by
      by_contra h
      exact (hφq (lt_of_le_of_ne hq (Ne.symm h))).ne' hφz
    refine ⟨hqz,hφz,?_⟩
    intro b c hab hbc
    rcases hbc.eq_or_lt with h | h
    · rw [h]
    obtain ⟨_,here⟩ := hscale.2 b c (ha.trans hab) h
    have hj : (∫ t in b..c, Phi ψ q + (n (Ici t)).toReal) = 0 := by
      calc
        _ = ∫ t in b..c, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_le h.le] at ht
          have hm : n (Ici t) = 0 := measure_mono_null
            (fun z hz => hab.trans_le (ht.1.trans hz)) hnz
          simp [hφz,hm]
        _ = 0 := by simp
    rw [hj,neg_zero,Real.exp_zero,mul_one] at here
    exact here

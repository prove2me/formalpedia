-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sourceSuppliedDownwardTransformPositiveV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:45:57.51118+00:00
-- url     : https://prove2.me/submissions/22cf19fd-c998-4df9-a8e8-8ecd3a64c447

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_dd.hex_90.Thm_Kyprianou_Ch08_StageB_source_result8_1_v2
import Theorems.hex_fd.hex_bf.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W) (q x : ℝ) (hq : 0 < q) :
    0 < Phi ψ q ∧ downExpectation P D.X q x =
      Zscale q (W q) x - q / Phi ψ q * W q x := by
  have hψ0 : ψ 0 = 0 := by
    have hh := (hψ 0 1 le_rfl (by norm_num)).2
    change ψ 0 = Real.log (∫ ω, Real.exp (0 * D.X 1 ω) ∂P) / ((1 : ℝ≥0) : ℝ) at hh
    simpa [measureReal_def, integral_const] using hh
  have hh := hW q hq.le
  have hPhiPos : 0 < Phi ψ q := by
    have h0 := hh.1.2.1.1
    have hV := hh.1.2.1.2
    by_contra! hp
    have heq : Phi ψ q = 0 := le_antisymm hp h0
    rw [heq,hψ0] at hV
    exact hq.ne hV
  refine ⟨hPhiPos,?_⟩
  obtain ⟨ψ',W',hψ',hW',hDown,_⟩ := source_result8_1_v2 Ω P D
  have hEqψ (b : ℝ) (hb : 0 ≤ b) : ψ b = ψ' b :=
    (hψ b 1 hb (by norm_num)).2.trans (hψ' b 1 hb (by norm_num)).2.symm
  have hPhi : Phi ψ q = Phi ψ' q := by
    unfold Phi
    congr 1
    ext b
    constructor <;> rintro ⟨hb,h⟩
    · exact ⟨hb,(hEqψ b hb).symm.trans h⟩
    · exact ⟨hb,(hEqψ b hb).trans h⟩
  have hh' := hW' q hq.le
  have hcont := hh.2.2.2.1
  have hcont' := hh'.2.2.2.1
  have hEqPos : EqOn (W q) (W' q) (Ioi (0 : ℝ)) := by
    apply AvramDividend.Classical.continuousOn_Ioi_eq_of_laplace_eq (W q) (W' q) (Phi ψ q)
      (hcont.mono Ioi_subset_Ici_self) (hcont'.mono Ioi_subset_Ici_self)
      (fun b _ => hh.2.2.1 b) (fun b _ => hh'.2.2.1 b)
    intro b hb
    have hb0 := hPhiPos.le.trans hb.le
    have h1 := hh.2.2.2.2.2 b hb0 hb
    have h2 := hh'.2.2.2.2.2 b hb0 (hPhi ▸ hb)
    refine ⟨h1.1,h2.1,?_⟩
    rw [h1.2,h2.2,hEqψ b hb0]
  have hEqClosed := hEqPos.of_subset_closure hcont hcont' Ioi_subset_Ici_self
    (by rw [closure_Ioi])
  have hEqW : W q = W' q := by
    funext z
    by_cases h : 0 ≤ z
    · exact hEqClosed h
    · rw [hh.2.1 z (lt_of_not_ge h),hh'.2.1 z (lt_of_not_ge h)]
  rw [hPhi,hEqW]
  exact hDown q x hq

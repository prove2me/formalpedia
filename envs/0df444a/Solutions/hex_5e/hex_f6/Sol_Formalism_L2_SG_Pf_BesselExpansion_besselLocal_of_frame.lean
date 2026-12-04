-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BesselExpansion.besselLocal_of_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:25:15.549084+00:00
-- url     : https://prove2.me/submissions/f09b4b4f-662f-4ca1-b3bf-8e033719d992

import Definitions.hex_ed.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BesselExpansion
import Definitions.hex_09.hex_08.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceExpansion
import Definitions.hex_65.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_UniformTheoremBOfLocalFrame
import Theorems.hex_1f.hex_5c.Thm_Formalism_L2_SG_Pf_BesselExpansion_bpLocS_of_1
import Theorems.hex_46.hex_fc.Thm_Formalism_L2_SG_Pf_BesselExpansion_gapX_ge
import Theorems.hex_14.hex_a9.Thm_Formalism_MainNotions_OnePlaceExpansion_frame_bound_of_bessel_torus
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BesselExpansion
open MeasureTheory Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.BesselShellMomentBounds Formalism.MainNotions.RotatedPoints Formalism.MainNotions.S.Pv.Frames
namespace Formalism.L2.SG.Pf.BesselExpansion
theorem _root_.solution (h : BesselExpansionLocalFrame) : BesselExpansionLocal := by
  intro Aw Ch hAw
  obtain ⟨C1, C2, CA, Cinf, Cgf, Cg₀, hCg₀, hOB, hB⟩ := h Aw Ch hAw
  refine ⟨C1, C2 + 2 * Ch * 2 + Ch * CA, CA, Cinf, max (max Cg₀ 2) (Cgf + 2 * |Cinf|),
    le_trans (le_max_right _ _) (le_max_left _ _), fun Cg hCg D => ?_⟩
  have hCg1 : Cg₀ ≤ Cg := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hCg
  have hCg2 : 2 ≤ Cg := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hCg
  have hCg3 : Cgf + 2 * |Cinf| ≤ Cg := le_trans (le_max_right _ _) hCg
  obtain ⟨dist', A, hA, hQ, hB1⟩ := hB Cg hCg1 D
  refine ⟨dist', A, hA, hQ, ?_⟩
  have hX := gapX_ge D.R.rS D.R.k
  set M : ℝ := ((2 * D.R.rS + 2 : ℕ) : ℝ) with hM
  set X : ℝ := M ^ ((9 : ℝ) / 2) *
    (((3 * (D.R.rS + 1) : ℕ) : ℝ) * ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 2 + ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 3)
    with hXdef
  have hM3 : 0 ≤ M ^ 3 := by positivity
  have hX0 : 0 ≤ X := le_trans hM3 hX
  have hgap : Cgf * M ^ ((9 : ℝ) / 2) *
        (((3 * (D.R.rS + 1) : ℕ) : ℝ) * ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 2 + ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 3) ≤
      Cg * M ^ ((9 : ℝ) / 2) *
        (((3 * (D.R.rS + 1) : ℕ) : ℝ) * ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 2 + ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 3) -
        2 * (Cinf * M ^ 3) := by
    rw [mul_assoc Cgf, mul_assoc Cg, ← hXdef]
    have h1 : (Cgf + 2 * |Cinf|) * X ≤ Cg * X := mul_le_mul_of_nonneg_right hCg3 hX0
    have h2 : Cinf * M ^ 3 ≤ |Cinf| * M ^ 3 := mul_le_mul_of_nonneg_right (le_abs_self _) hM3
    have h3 : |Cinf| * M ^ 3 ≤ |Cinf| * X := mul_le_mul_of_nonneg_left hX (abs_nonneg _)
    nlinarith
  exact bpLocS_of_1 hCg2 (by norm_num) hA (by norm_num) hgap
    (Formalism.MainNotions.OnePlaceExpansion.frame_bound_of_bessel_torus D Cgf 2 le_rfl (hOB D)) hB1
end Formalism.L2.SG.Pf.BesselExpansion

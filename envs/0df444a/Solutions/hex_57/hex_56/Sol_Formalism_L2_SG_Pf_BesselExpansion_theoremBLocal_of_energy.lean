-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BesselExpansion.theoremBLocal_of_energy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:47:55.206576+00:00
-- url     : https://prove2.me/submissions/04421259-ed28-4173-bd64-0fe10211ae1f

import Definitions.hex_65.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_UniformTheoremBOfLocalFrame
import Definitions.hex_05.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_TopLevelBesselOfHypothesis
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_fa.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_TBBTie
import Theorems.hex_f3.hex_1e.Thm_Formalism_L2_SG_Pf_BesselExpansion_weightTie
import Theorems.hex_d8.hex_75.Thm_Formalism_L2_SG_Pf_BesselExpansion_bpLoc1_of_tbb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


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
open MeasureTheory Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.BesselShellMomentBounds Formalism.MainNotions.BigCellDensity
open scoped InnerProductSpace
namespace Formalism.L2.SG.Pf.BesselExpansion
theorem _root_.solution (hNS : NScale1) (hE : EnergyTie) (h : TheoremBLocalExpansion) : BesselExpansionLocalFrame := by
  intro Aw Ch hAw
  obtain ⟨C1, C₄, CA, Cinf, Cgf, Cgc, Cg₀, hCg₀, hC4, hOB, hCC, hmain⟩ := h Aw Ch hAw
  refine ⟨C1, C₄ + 8, CA, Cinf, Cgf, max Cg₀ (Cgc + 2 * |Cinf|), le_trans hCg₀ (le_max_left _ _), hOB, ?_⟩
  intro Cg hCg D
  obtain ⟨dist', A, hA, hQ, hT⟩ := hmain Cg (le_trans (le_max_left _ _) hCg) D
  refine ⟨dist', A, hA, hQ, hNS D Ch Cg dist' _ A (C₄ + 8) 5 ?_⟩
  refine bpLoc1_of_tbb (le_trans hCg₀ (le_trans (le_max_left _ _) hCg)) (by norm_num) hC4 ?_ weightTie hE hCC hT
  have hd : 2 * |Cinf| ≤ Cg - Cgc := by linarith [le_trans (le_max_right Cg₀ (Cgc + 2 * |Cinf|)) hCg]
  have hX : (2:ℝ) ≤ ((2 * D.R.rS + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * D.R.rS + 2)
  have hX30 : (0:ℝ) ≤ ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 3 := by positivity
  have hX3 : ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 3 ≤ ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ ((9 : ℝ) / 2) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h1 : (1:ℝ) ≤ ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ 2 * D.R.rS + D.R.k + 1)
  have hQ1 : (1:ℝ) ≤ ((3 * (D.R.rS + 1) : ℕ) : ℝ) * ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 2 +
      ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 3 := by
    have h3 : (1:ℝ) ≤ ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 3 := one_le_pow₀ h1
    have h4 : (0:ℝ) ≤ ((3 * (D.R.rS + 1) : ℕ) : ℝ) * ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 2 := by positivity
    linarith
  have ha0 : 0 ≤ Cg - Cgc := le_trans (by positivity) hd
  have hY0 : (0:ℝ) ≤ ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ ((9 : ℝ) / 2) := le_trans hX30 hX3
  have s1 : (Cg - Cgc) * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ ((9 : ℝ) / 2) ≤
      (Cg - Cgc) * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ ((9 : ℝ) / 2) *
        (((3 * (D.R.rS + 1) : ℕ) : ℝ) * ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 2 +
          ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) ^ 3) :=
    le_mul_of_one_le_right (mul_nonneg ha0 hY0) hQ1
  have s2 : (Cg - Cgc) * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 3 ≤
      (Cg - Cgc) * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ ((9 : ℝ) / 2) :=
    mul_le_mul_of_nonneg_left hX3 ha0
  have s3 : 2 * Cinf * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 3 ≤ (Cg - Cgc) * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 3 :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self Cinf]) hX30
  nlinarith [s1, s2, s3]
end Formalism.L2.SG.Pf.BesselExpansion

-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.log_mass_ratio_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:55:57.148205+00:00
-- url     : https://prove2.me/submissions/a9e12f96-67ff-4b1b-b9ff-b5807fedac6e

import Definitions.hex_d7.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_PartFiveExplicitOfPropositions
import Definitions.hex_c9.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaFiveOneOfTheoremTwo
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_78.hex_e4.Thm_Formalism_MainNotions_StandardLattice_host_v_pos
import Theorems.hex_9e.hex_f9.Thm_Formalism_MainNotions_StandardLattice_lVal_pos
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (D : D7) (M : ℕ) (hM : 2 ≤ M) :
    letI := D.host.cmStar
    Real.log (ratioH D M) = (D.R.f : ℝ) * (Real.log (((M - 1).factorial : ℕ) : ℝ) +
      M * Real.log (D.host.v / Real.pi)) - (D.R.f : ℝ) / 2 * Real.log (2 * D.host.v) +
      Real.log (Formalism.HermitianLatticesTheory.lValEta D.host.E M) := by
  have hv := host_v_pos D
  have hL := lVal_pos D M hM
  unfold ratioH
  have hfac : (0 : ℝ) < (((M - 1).factorial : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hvp : 0 < D.host.v / Real.pi := div_pos hv Real.pi_pos
  have h2v : (0 : ℝ) < 2 * D.host.v := by linarith
  have hA : 0 < (((M - 1).factorial : ℕ) : ℝ) * (D.host.v / Real.pi) ^ M := mul_pos hfac (pow_pos hvp M)
  have hS : 0 < Real.sqrt ((2 * D.host.v) ^ D.R.f) := Real.sqrt_pos.mpr (pow_pos h2v _)
  rw [Real.log_mul (div_pos (pow_pos hA _) hS).ne' hL.ne', Real.log_div (pow_pos hA _).ne' hS.ne',
    Real.log_pow, Real.log_mul hfac.ne' (pow_pos hvp M).ne', Real.log_pow,
    Real.log_sqrt (pow_pos h2v _).le, Real.log_pow]
  ring
end Formalism.MainNotions.StandardLattice

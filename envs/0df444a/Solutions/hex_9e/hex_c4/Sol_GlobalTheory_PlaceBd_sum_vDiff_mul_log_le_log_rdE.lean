-- Prove2me | solution 1 for GlobalTheory.PlaceBd.sum_vDiff_mul_log_le_log_rdE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:06:34.839568+00:00
-- url     : https://prove2.me/submissions/10fee2a9-e697-4a3e-96f4-70f1b05c3d7e

import Mathlib
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_8c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPadicValNatMulLogLeLog
import Definitions.hex_7a.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumValuationLogLeLogDiscriminant
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_1d.hex_d3.Thm_GlobalTheory_MeanTop_sum_padicValNat_mul_log_le_log
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier AlgebraicGeometry CategoryTheory
open GlobalTheory GlobalTheory.PlaceBd
namespace GlobalTheory.PlaceBd
theorem _root_.solution :
    ∀ (D : D7) (T : Finset ℕ), (∀ p ∈ T, p.Prime) →
    ∑ p ∈ T, vDiff D.host.E p * Real.log p ≤ Real.log D.host.rdE := by
  intro D T hT
  have hn : (0 : ℝ) < (Module.finrank ℚ D.host.E : ℝ) := by exact_mod_cast Module.finrank_pos
  have hd : (0 : ℝ) < |(discr D.host.E : ℝ)| := by
    rw [abs_pos]; exact_mod_cast discr_ne_zero D.host.E
  have hc : (((discr D.host.E).natAbs : ℕ) : ℝ) = |(discr D.host.E : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hr : Real.log D.host.rdE =
      Real.log ((discr D.host.E).natAbs : ℕ) / (Module.finrank ℚ D.host.E : ℝ) := by
    rw [hc]
    unfold Host.rdE
    rw [Real.log_rpow hd]; ring
  rw [hr]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (GlobalTheory.MeanTop.sum_padicValNat_mul_log_le_log (discr D.host.E).natAbs T hT) hn.le)
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [vDiff]; ring
end GlobalTheory.PlaceBd

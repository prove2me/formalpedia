-- Prove2me | solution 1 for Formalism.MainNotions.TheoremBConstants.rdE_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:18:03.702377+00:00
-- url     : https://prove2.me/submissions/7db592fc-d0d0-4df6-8693-21104da8b14f

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_96.hex_ed.Def_Formalism_FlagUnipotentLattices_BlockMinorAbsoluteFromExplicit
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants
import Theorems.hex_ca.hex_8a.Thm_Formalism_MainNotions_TheoremBConstants_bp_mul
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_e5.hex_32.Thm_Formalism_MainNotions_S_rdE_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TheoremBConstants
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.BesselShellMomentBounds
variable (D : D7)
namespace Formalism.MainNotions.TheoremBConstants
theorem _root_.solution (b Ch : ℝ) (hb : 2 ≤ b) (hka : 0 < kaRe D) (hkinv : (kaRe D)⁻¹ ≤ b ^ Ch) :
    D.host.rdE ≤ b ^ (3 + Ch) := by
  have hrd := rdE_pos D
  have hg0 : (1 : ℝ) ≤ (D.host.g 0 : ℝ) := by exact_mod_cast (D.host.g_prime 0).one_lt.le
  have hg1 : (1 : ℝ) ≤ (D.host.g 1 : ℝ) := by exact_mod_cast (D.host.g_prime 1).one_lt.le
  have hgg : (1 : ℝ) ≤ (D.host.g 0 : ℝ) * (D.host.g 1 : ℝ) := by nlinarith
  have e : (kaRe D)⁻¹ = (D.host.g 0 : ℝ) * (D.host.g 1 : ℝ) * D.host.rdE / (2 * Real.pi) := by
    unfold kaRe Formalism.BasicNotions.Host.ka Formalism.BasicNotions.Host.v
    have := Real.pi_pos
    field_simp
  have h1 : D.host.rdE ≤ 2 * Real.pi * (kaRe D)⁻¹ := by
    rw [e]
    have hpi := Real.pi_pos
    have : 2 * Real.pi * ((D.host.g 0 : ℝ) * (D.host.g 1 : ℝ) * D.host.rdE / (2 * Real.pi)) =
        (D.host.g 0 : ℝ) * (D.host.g 1 : ℝ) * D.host.rdE := by field_simp
    rw [this]
    nlinarith
  have h2 : 2 * Real.pi ≤ b ^ (3 : ℝ) := by
    have : (2 : ℝ) ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ (by norm_num) hb 3
    have h4 := Real.pi_le_four
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    linarith
  exact h1.trans (bp_mul (by linarith) h2 hkinv (by positivity) (inv_nonneg.2 hka.le))
end Formalism.MainNotions.TheoremBConstants

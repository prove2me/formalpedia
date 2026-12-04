-- Prove2me | solution 1 for Formalism.L2.KerInert.ThetaInverseLemmas.pow_dvd_of_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T17:31:55.729491+00:00
-- url     : https://prove2.me/submissions/03764cc9-9176-4553-a27d-c3e6a871ae07

import Definitions.hex_4c.hex_6c.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMInv
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Definitions.hex_74.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_OkpDict
import Definitions.hex_f5.hex_d1.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_UnitSubstOfLoc
import Theorems.hex_b0.hex_2d.Thm_Formalism_L2_KerInert_ThetaInverseLemmas_norm_p_cp
import Theorems.hex_3d.hex_ec.Thm_Formalism_MainNotions_Ext_CutA_norm_int_cp
import Theorems.hex_80.hex_e8.Thm_PI_OkpW_norm_p_cp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism.L2.KerInert.ThetaInverseLemmas
open Formalism.MainNotions.GL3Theta Formalism.MainNotions.Ext Formalism.MainNotions.Ext.CutA IntegralOrthonormalChange
variable (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
namespace Formalism.L2.KerInert.ThetaInverseLemmas
theorem _root_.solution (t : ℤ) (e : ℕ) (h : ‖(t : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ ^ e) : ((p : ℤ) ^ e) ∣ t := by
  rw [norm_int_cp, norm_p_cp] at h
  apply PadicInt.norm_int_le_pow_iff_dvd.1
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact h
end Formalism.L2.KerInert.ThetaInverseLemmas

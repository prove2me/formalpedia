-- Prove2me | solution 1 for Formalism.IndefR.CxPass.BlockMetrics.metOf_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:58:47.071016+00:00
-- url     : https://prove2.me/submissions/5098157a-916f-4060-a2fb-d2992c1f372d

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_50.hex_4e.Def_Formalism_BranchSandwichDivisors_StatementL
import Definitions.hex_ae.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassMet
import Theorems.hex_6c.hex_70.Thm_Formalism_IndefR_CxPass_BlockMetrics_inv_smul_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass Formalism.IndefR.CxPass.BlockMetrics
open Formalism.L2.DIV
namespace Formalism.IndefR.CxPass.BlockMetrics
theorem _root_.solution {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ) (c : ℝ) (hc : 0 < c) :
    metOf ((c : ℂ) • Y) = (((c ^ 2)⁻¹ : ℝ) : ℂ) • metOf Y := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  unfold metOf
  rw [inv_smul_ne _ hc', Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  push_cast
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  ring
end Formalism.IndefR.CxPass.BlockMetrics

-- Prove2me | solution 1 for GlobalTheory.UnipVol.exists_pow_expansion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:07:37.530161+00:00
-- url     : https://prove2.me/submissions/601faa41-fbf8-428d-8939-662179865bcb

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_8b.hex_f6.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepDataRec
import Definitions.hex_e8.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NatCastMemOfPrimeDvdAbsNorm
import Definitions.hex_84.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnipotentLevelNilpotent
import Theorems.hex_5a.hex_34.Thm_GlobalTheory_UnipVol_exists_one_add_X_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.DIV Classical
open GlobalTheory GlobalTheory.UnipVol
open Polynomial
namespace GlobalTheory.UnipVol
theorem _root_.solution (m k : ℕ) :
    ∃ v : ℤ[X], ((1 + X : ℤ[X]) ^ m - 1) ^ k = (m : ℤ[X]) ^ k * X ^ k + X ^ (k + 1) * v := by
  obtain ⟨w, hw⟩ := exists_one_add_X_pow m
  obtain ⟨z, hz⟩ := sub_dvd_pow_sub_pow ((m : ℤ[X]) + X * w) (m : ℤ[X]) k
  refine ⟨w * z, ?_⟩
  rw [hw, mul_pow]
  have : ((m : ℤ[X]) + X * w) ^ k = (m : ℤ[X]) ^ k + ((m : ℤ[X]) + X * w - (m : ℤ[X])) * z := by rw [← hz]; ring
  rw [this]
  ring
end GlobalTheory.UnipVol

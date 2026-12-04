-- Prove2me | solution 1 for GlobalTheory.Pst.smul_phiB_tInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:19:49.448264+00:00
-- url     : https://prove2.me/submissions/c92f425a-51e2-46a6-ac99-88eab1cdf2b7

import Mathlib
import Definitions.hex_df.hex_26.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalLetter
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Theorems.hex_63.hex_16.Thm_GlobalTheory_Pst_tInv_mul
import Theorems.hex_21.hex_be.Thm_GlobalTheory_Pst_isUnit_tB
import Theorems.hex_99.hex_52.Thm_GlobalTheory_Pst_localPrime_frobenius_periodT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne
open GlobalTheory GlobalTheory.Pst
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (ι : Om l ≃+* ℂ)
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
variable (K : FinExt l)
namespace GlobalTheory.Pst
theorem _root_.solution : (l : ℚ_[l]) • P.φB (tInv P) = tInv P := by
  have h := congrArg P.φB (tInv_mul P)
  rw [map_mul, map_one, localPrime_frobenius_periodT, mul_smul_comm, ← smul_mul_assoc] at h
  exact (isUnit_tB P).mul_right_cancel (h.trans (tInv_mul P).symm)
end GlobalTheory.Pst

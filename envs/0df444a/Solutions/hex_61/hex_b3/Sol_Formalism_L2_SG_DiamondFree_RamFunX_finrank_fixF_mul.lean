-- Prove2me | solution 1 for Formalism.L2.SG.DiamondFree.RamFunX.finrank_fixF_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:37:03.061261+00:00
-- url     : https://prove2.me/submissions/66c1783d-6f6f-43b2-af95-afb828c67674

import Mathlib
import Definitions.hex_b4.hex_37.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_ClassAct
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_c0.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_DiamondFree
import Theorems.hex_2d.hex_ee.Thm_Formalism_L2_SG_DiamondFree_RamFunX_isProj_fixF
import Theorems.hex_98.hex_a2.Thm_Formalism_L2_SG_DiamondFree_RamFunX_trace_nmF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.DiamondFree
open Formalism.L2.Col Formalism.BasicNotions Formalism.HermitianLatticesTheory
open Formalism.L2.SG.DiamondFree.RamFunX
open Formalism.L2.Col.RamFun
variable (K : Type) [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (G : ι → Type) [∀ i, CommGroup (G i)]
  [∀ i, Fintype (G i)] (M : Type) [AddCommGroup M] [Module K M]
variable [CharZero K]
variable [FiniteDimensional K M]
namespace Formalism.L2.SG.DiamondFree.RamFunX
theorem _root_.solution (i : ι) :
    finrank K (fixF K G M i) * Fintype.card (G i) = finrank K ((∀ i, G i) → M) := by
  have h := (isProj_fixF K G M i).trace
  rw [map_smul, trace_nmF, smul_eq_mul] at h
  have hc : (Fintype.card (G i) : K) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have : ((finrank K (fixF K G M i) * Fintype.card (G i) : ℕ) : K) =
      ((finrank K ((∀ i, G i) → M) : ℕ) : K) := by
    push_cast
    rw [← h, mul_comm, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  exact_mod_cast this
end Formalism.L2.SG.DiamondFree.RamFunX

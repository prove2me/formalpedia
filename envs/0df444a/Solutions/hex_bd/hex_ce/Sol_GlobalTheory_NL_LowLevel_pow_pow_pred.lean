-- Prove2me | solution 1 for GlobalTheory.NL.LowLevel.pow_pow_pred
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:05:32.96961+00:00
-- url     : https://prove2.me/submissions/62c7b2c6-4382-4536-bcee-7eec51dea294

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_05.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLevelExpansionAtRootOfUnity
import Definitions.hex_e9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_8c.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeExpansionsStdBelowLevelStatement
import Definitions.hex_f7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineFrobeniusBijOnLettersDirectSumStatement
import Definitions.hex_01.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExpansionsLowAndPullback
import Theorems.hex_cc.hex_a4.Thm_GlobalTheory_Decompl_Near_pow_mul
import Theorems.hex_19.hex_4f.Thm_GlobalTheory_MemLoc_IsTiltOf_pow_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.LowLevel
namespace GlobalTheory.NL.LowLevel
theorem _root_.solution {L : Type} [Field L] {l s : ℕ} (hs : 1 ≤ s) {ζ : L}
    (h : IsPrimitiveRoot ζ (l ^ s)) : (ζ ^ l) ^ (l ^ (s - 1)) = 1 := by
  rw [← pow_mul, ← pow_succ', Nat.sub_add_cancel hs]
  exact h.pow_eq_one
end GlobalTheory.NL.LowLevel

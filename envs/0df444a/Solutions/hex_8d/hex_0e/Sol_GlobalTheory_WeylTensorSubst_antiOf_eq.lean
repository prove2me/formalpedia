-- Prove2me | solution 1 for GlobalTheory.WeylTensorSubst.antiOf_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:36:08.202739+00:00
-- url     : https://prove2.me/submissions/ac69517d-7606-4677-b450-96afb3e96c1f

import Mathlib
import Definitions.hex_72.hex_70.Def_Formalism_UnipotentAdelicQuotients_WeylLatDual
import Definitions.hex_6e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFunApply
import Definitions.hex_49.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeylRowActionMemWeylLatticeSquare
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_47.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ClosedBallValuationSubringToSubring
import Definitions.hex_68.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeylLatticeDualInvariantUnit
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.WeylTensorSubst
namespace GlobalTheory.WeylTensorSubst
theorem _root_.solution {n : ℕ} (ν : Fin n → ℕ) (s : Fin n) :
    antiOf ν s = drop ν s + Formalism.GradedWeylDivisibility.nuNext (antiOf ν) s := by
  unfold antiOf
  rw [Finset.Ici_eq_cons_Ioi, Finset.sum_cons]
  congr 1
  unfold Formalism.GradedWeylDivisibility.nuNext
  split_ifs with h
  · congr 1
    ext t
    simp only [Finset.mem_Ioi, Finset.mem_Ici, Fin.lt_def, Fin.le_iff_val_le_val]
    omega
  · have : Finset.Ioi s = ∅ := by
      ext t
      simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, Fin.lt_def, not_lt]
      omega
    rw [this, Finset.sum_empty]
end GlobalTheory.WeylTensorSubst

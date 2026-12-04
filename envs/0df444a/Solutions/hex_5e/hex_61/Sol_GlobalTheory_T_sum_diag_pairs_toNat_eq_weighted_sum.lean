-- Prove2me | solution 1 for GlobalTheory.T.sum_diag_pairs_toNat_eq_weighted_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:51:48.193548+00:00
-- url     : https://prove2.me/submissions/668c27c0-af85-4607-aa9d-d5ea71446fef

import Mathlib
import Definitions.hex_f8.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumDiagPairsToNatEqWeightedSum
import Definitions.hex_94.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagPairs
import Definitions.hex_b7.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumDiagPairsToNatEqWeightedSumStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_4d.hex_55.Thm_GlobalTheory_CompanionTheory_IwJac_sum_diagPairs_toNat
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix ValuativeRel GlobalTheory.CompanionTheory.IwJac
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (x : Fin n → ℤ), StrictAnti x → ((∑ d ∈ Finset.range n, ∑ p ∈ diagPairs n d, (x p.1 - x p.2).toNat : ℕ) : ℤ) = ∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℕ)) * x i := by
  first | exact @GlobalTheory.CompanionTheory.IwJac.sum_diagPairs_toNat | exact GlobalTheory.CompanionTheory.IwJac.sum_diagPairs_toNat | (intros; apply GlobalTheory.CompanionTheory.IwJac.sum_diagPairs_toNat <;> assumption)
end _root_.GlobalTheory.T

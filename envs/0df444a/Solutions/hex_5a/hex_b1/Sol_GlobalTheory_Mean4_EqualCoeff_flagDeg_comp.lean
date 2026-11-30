-- Prove2me | solution 1 for GlobalTheory.Mean4.EqualCoeff.flagDeg_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:44:34.832337+00:00
-- url     : https://prove2.me/submissions/c0325200-3c6f-4919-934d-640a74a9b01e

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_1a.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqualCoeffsOfSymmetric
import Definitions.hex_59.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeRenameInvariant
import Definitions.hex_ba.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShapeChangeOfRelabelling
import Theorems.hex_eb.hex_2d.Thm_GlobalTheory_Mean4_EqualCoeff_rename_linRoot
import Theorems.hex_f7.hex_f8.Thm_GlobalTheory_FlagPerm_degFl_rename_perm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open GlobalTheory GlobalTheory.Mean4 GlobalTheory.Mean4.EqualCoeff
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.Mean4.EqualCoeff
theorem _root_.solution (σ : Equiv.Perm ι) (u : ι → Fin N → ℝ) :
    flagDeg ι N (fun τ => u (σ τ)) = flagDeg ι N u := by
  unfold flagDeg
  rw [← GlobalTheory.FlagPerm.degFl_rename_perm ι N σ, map_pow, rename_linRoot]
end GlobalTheory.Mean4.EqualCoeff

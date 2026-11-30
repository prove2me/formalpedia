-- Prove2me | solution 1 for GlobalTheory.FlagPoly.WallDiv.delPol_homog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:53:37.060498+00:00
-- url     : https://prove2.me/submissions/45b00074-473e-4056-b08f-00f721723730

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_b8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XSubXDvdOfVanishOnOpenHyperplane
import Definitions.hex_57.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingOnWallsDivisible
import Theorems.hex_96.hex_cd.Thm_GlobalTheory_FlagPoly_WallDiv_delPol_eq
import Theorems.hex_77.hex_34.Thm_Formalism_DegreeFormula_PermutationPointDegree_sum_delta


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
noncomputable section
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.WallDiv
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.FlagPoly.WallDiv
theorem _root_.solution : (delPol ι N).IsHomogeneous (dimFl ι N) := by
  rw [delPol_eq]
  have : dimFl ι N = ∑ _τ : ι, ∑ a : Fin N, ∑ _b ∈ Finset.Ioi a, 1 := by
    simp [dimFl, ← PermutationPointDegree.sum_delta]
  rw [this]
  refine IsHomogeneous.prod _ _ _ fun τ _ => IsHomogeneous.prod _ _ _ fun a _ =>
    IsHomogeneous.prod _ _ _ fun b _ => (isHomogeneous_X _ _).sub (isHomogeneous_X _ _)
end GlobalTheory.FlagPoly.WallDiv

-- Prove2me | solution 1 for GlobalTheory.T.wall_bound_of_poly_size
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:32:04.256816+00:00
-- url     : https://prove2.me/submissions/9db462bf-5b59-4c69-963c-36d0d7b20aba

import Mathlib
import Definitions.hex_bc.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WallBoundOfPolySize
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_05.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WallBoundOfPolySizeStatement
import Theorems.hex_7f.hex_34.Thm_GlobalTheory_Mean4_wallBd_of_wallSmall


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (Y : ShimX D.what₂.Tau), ∀ (A : SlopeTestRemainingChoices Y), ∀ (Φ : ℝ → Fn Y), 2 < D.R.f * (Y.N - 1) → PolySize A Φ → Agree A → WallSmall A → WallBd Φ := by
  first | exact @GlobalTheory.Mean4.wallBd_of_wallSmall | exact GlobalTheory.Mean4.wallBd_of_wallSmall | (intros; apply GlobalTheory.Mean4.wallBd_of_wallSmall <;> assumption)
end _root_.GlobalTheory.T

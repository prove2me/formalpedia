-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.sgKS_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T08:15:13.992635+00:00
-- url     : https://prove2.me/submissions/84b4ebf9-efa7-43e8-91f3-74a38991a780

import Definitions.hex_c5.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NormalWeightCovectorZero
import Definitions.hex_00.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TopKeyFormSelfSoft

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt
variable {X : Loc} [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF X.p X.n') O]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (j : Fin (numSeg X.TT)) (i : Fin (segS X.TT j)) (P : ℕ) :
    sgKS O X j i ^ P = MvPolynomial.X ((topStart X j, true), 0) ^ (X.p ^ (segDists X.TT j).get i * P) *
      MvPolynomial.X ((topOdd X j i, false), 0) ^ P := by
  rw [sgKS, mul_pow, ← pow_mul]
end Formalism.MainNotions.ColumnSystems.Pf

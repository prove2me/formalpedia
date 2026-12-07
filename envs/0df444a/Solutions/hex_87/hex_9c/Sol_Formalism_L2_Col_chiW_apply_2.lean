-- Prove2me | solution 2 for Formalism.L2.Col.chiW_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:40:56.915488+00:00
-- url     : https://prove2.me/submissions/ced8093a-2f7e-4598-b8ca-31368f871e64

import Mathlib
import Definitions.hex_92.hex_93.Def_Formalism_LocalToGlobal_Columns_BrpStarLatLattice
import Definitions.hex_45.hex_92.Def_Formalism_LocalToGlobal_Columns_BrpAevalScaleMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
variable (K : Type) [Field K] {n : ℕ}
theorem solution (lam : DomWeight n) (g : GL (Fin n) K) :
    chiW K lam g = LinearMap.det (rhoK (oneW lam) (fun _ => g)) := by 
  rfl

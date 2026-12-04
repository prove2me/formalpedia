-- Prove2me | solution 1 for Formalism.L2.Col.chiW_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:17:21.600532+00:00
-- url     : https://prove2.me/submissions/37f8b7e3-969c-416d-a3bc-7e2cc2fd1595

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
namespace Formalism.L2.Col
theorem _root_.solution (lam : DomWeight n) (g : GL (Fin n) K) :
    chiW K lam g = LinearMap.det (rhoK (oneW lam) (fun _ => g)) := rfl
end Formalism.L2.Col

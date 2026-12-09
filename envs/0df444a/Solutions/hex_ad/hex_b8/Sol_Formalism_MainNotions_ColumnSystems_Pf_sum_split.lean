-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.sum_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T17:38:04.958597+00:00
-- url     : https://prove2.me/submissions/56f51514-8400-4929-b996-a12bf790dd61

import Definitions.hex_61.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_PreSys
import Definitions.hex_54.hex_10.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_DivDerZero
import Definitions.hex_92.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MonomialSumEqProdTensor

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
open Formalism.MainNotions.G MvPolynomial
attribute [instance] PreSys.finC PreSys.finM
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {κ : Type} [Fintype κ] (mult u d : κ → ℕ) (hu : ∀ a, u a ≤ mult a) :
    ∑ a, (mult a - u a) * d a + ∑ a, u a * d a = ∑ a, mult a * d a := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Nat.add_mul, Nat.sub_add_cancel (hu a)]
end Formalism.MainNotions.ColumnSystems.Pf

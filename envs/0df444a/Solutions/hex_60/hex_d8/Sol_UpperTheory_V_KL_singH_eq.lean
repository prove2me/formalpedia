-- Prove2me | solution 1 for UpperTheory.V.KL.singH_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:56:02.587649+00:00
-- url     : https://prove2.me/submissions/f573f552-e54b-404f-886b-7b885fb0b705

import Definitions.hex_07.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_StabDirectedSystem
import Definitions.hex_34.hex_5d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_IsAcyclicSpace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory unitInterval
open scoped Topology
open UpperTheory UpperTheory.V UpperTheory.V.KL
namespace UpperTheory.V.KL
theorem _root_.solution (X : TopCat.{0}) (n : ℕ) :
    singH X n = ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj ZZ).obj X := rfl
end UpperTheory.V.KL

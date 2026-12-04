-- Prove2me | solution 1 for UpperTheory.V.Loc.contAction_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:56:14.452697+00:00
-- url     : https://prove2.me/submissions/47195e7a-e92e-4bde-8085-ab7b45c87750

import Definitions.hex_28.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsInertiaInfiniteCyclotomic
import Definitions.hex_b1.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDefs
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Loc
open Formalism.BasicNotions Formalism.BasicNotions.Loc UpperTheory.V.U3 ReciprocityTheory.Gal
variable {G B : Type} [Group G] [TopologicalSpace G] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
namespace UpperTheory.V.Loc
theorem _root_.solution {V : Type} [AddCommGroup V] [Module B V] [TopologicalSpace V] [ContinuousSMul B V]
    {a : G →* Bˣ} (ha : Continuous fun g => (a g : B)) {ρ : Representation B G V} (hρ : ContAction ρ) :
    ContAction (twist a ρ) :=
  (ha.comp continuous_fst).smul hρ
end UpperTheory.V.Loc

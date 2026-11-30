-- Prove2me | solution 1 for GlobalTheory.LocGL.clTwist_cl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:52:27.284168+00:00
-- url     : https://prove2.me/submissions/26a898fb-1076-4ac1-b2da-a71dce7eeb81

import Mathlib
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL
open GlobalTheory.Parabolic (Embeds isIrreducible_of_equiv mem_fixed)
open GlobalTheory GlobalTheory.LocGL
variable {G : Type} [Group G] [TopologicalSpace G]
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable [IsTopologicalGroup G]
namespace GlobalTheory.LocGL
theorem _root_.solution (σ : IrrRep G) (χ : G →* ℂˣ) (hχ : IsSmoothChar χ) :
    clTwist σ.cl χ hχ = (irrTwist σ χ hχ).cl :=
  IrrRep.cl_eq_iff.2 ⟨twistEquiv (equivRep σ).symm χ⟩
end GlobalTheory.LocGL

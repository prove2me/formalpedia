-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JN.wach_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:23:25.193981+00:00
-- url     : https://prove2.me/submissions/855e2e29-9a95-4ffc-9d69-af5b2c869f28

import Definitions.hex_62.hex_c4.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_Statement
import Definitions.hex_b3.hex_46.Def_Formalism_WachLatticeTwists_WachProductBases_WachConsequencesFurther
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_4f.hex_25.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_ShortExactSequenceHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JN
open Formalism.CoboundaryTransfers Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.N2
namespace Formalism.RepresentationBoundsCohomology.JN
theorem _root_.solution {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {B : Base O A} {M : ℕ}
    {D : Type} [AddCommGroup D] [Module A D] [Module O D] [IsScalarTower O A D]
    (V V' : WachMod B M D) (h1 : V.N = V'.N) (h2 : V.φ = V'.φ) (h3 : V.γ = V'.γ) : V = V' := by
  cases V; cases V'
  simp only at h1 h2 h3
  subst h1 h2 h3
  rfl
end Formalism.RepresentationBoundsCohomology.JN

-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JN.short_exact_sequence_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:15:11.434591+00:00
-- url     : https://prove2.me/submissions/01735b07-6a2c-4643-9f58-2ee02e93e538

import Definitions.hex_62.hex_c4.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_Statement
import Definitions.hex_b3.hex_46.Def_Formalism_WachLatticeTwists_WachProductBases_WachConsequencesFurther
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_4f.hex_25.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_ShortExactSequenceHolds
import Theorems.hex_6b.hex_6f.Thm_Formalism_RepresentationBoundsCohomology_N1_wach_top_statement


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
theorem _root_.solution : StatSES := by
  intro O A _ _ _ S ι _ pr D₀ D₁ D₂ _ _ _ _ _ _ _ _ _ _ _ _ W₀ W₁ W₂ E M h M₀ H hR hD a0 a1 a2 b0 b1
    b2 c0 c1 c2 hP6 hM hH
  obtain ⟨-, -, -, -, V₀, V₁, V₂, Sq, n0, n1, n2, p0, g0, p1, g1, p2, g2, hi, hp, -, hX, -⟩ :=
    wach_top_statement O A S ι pr D₀ D₁ D₂ W₀ W₁ W₂ E M h M₀ H H hR hD a0 a1 a2 b0 b1 b2 c0 c1 c2 hP6 hM
      (fun i => by have := hH i; omega) hH
  exact ⟨V₀, V₁, V₂, Sq, ⟨n0, p0, g0⟩, ⟨n1, p1, g1⟩, ⟨n2, p2, g2⟩, hi, hp, hX⟩
end Formalism.RepresentationBoundsCohomology.JN

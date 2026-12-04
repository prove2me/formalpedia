-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.SF.galois_theorem_with_generator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:06:52.947561+00:00
-- url     : https://prove2.me/submissions/d257550b-bcf5-43fb-94d1-603f31d38b93

import Definitions.hex_8b.hex_22.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremWithGenerator
import Definitions.hex_0c.hex_8d.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_GaloisTheoremWithExtension
import Definitions.hex_27.hex_b5.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_GaloisTheoremWithGenerator
import Theorems.hex_3b.hex_90.Thm_Formalism_RepresentationBoundsCohomology_SF_gen
import Theorems.hex_ae.hex_9c.Thm_Formalism_RepresentationBoundsCohomology_SF_cycBc
import Theorems.hex_62.hex_c6.Thm_Formalism_RepresentationBoundsCohomology_SF_galois_theorem_with_extension


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.SF
open Formalism.NG Formalism.RepresentationBoundsCohomology.FIN Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.ringDataObjects
namespace Formalism.RepresentationBoundsCohomology.SF
theorem _root_.solution : GaloisTheoremWithGenerator := by
  intro ℓ _ O _ _ _ _ X _ T d _ _ Ek Ω _ _ _ _ _ r π t ht bl χ₁ ε g₀ s₀ y hP hA h2 hG3 hg hcyc L ϖ hϖ
  obtain ⟨g1, g2⟩ := gen ℓ Fact.out O _ ε g₀ s₀ y hg
  obtain ⟨eB, e₁, s, hAB, O', i1, i2, i3, i4, i5, i6, e, he, hO⟩ := galois_theorem_with_extension ℓ O X T d Ek Ω r π t ht bl χ₁ ε g₀
    ⟨hP, hA, h2, hG3, fun i j _ _ h => g1 i j h⟩ L ϖ hϖ
  exact ⟨eB, e₁, s, hAB, O', i1, i2, i3, i4, i5, i6, e, he, hO, cycBc ℓ Ek Ω O O' ε hcyc, g2 O'⟩
end Formalism.RepresentationBoundsCohomology.SF

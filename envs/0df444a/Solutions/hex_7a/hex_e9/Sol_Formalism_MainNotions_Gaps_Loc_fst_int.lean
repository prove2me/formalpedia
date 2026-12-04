-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.Loc.fst_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:28:28.567726+00:00
-- url     : https://prove2.me/submissions/e9d10e21-36bb-422a-9ed6-9f66f5ea2873

import Definitions.hex_ae.hex_d1.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_CompletionIntegersIff
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_25.hex_c3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LocIdFr
import Theorems.hex_55.hex_39.Thm_Formalism_MainNotions_Gaps_Loc_hom_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.Loc
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.MainNotions.Gaps.Loc
theorem _root_.solution (w : HeightOneSpectrum (𝓞 F))
    (φ : E ⊗[F] w.adicCompletion F ≃+* w.adicCompletion F × w.adicCompletion F)
    (halg : ∀ a : w.adicCompletion F, φ ((1 : E) ⊗ₜ[F] a) = (a, a))
    (s : E ⊗[F] w.adicCompletion F) (hs : s ∈ intV E w) : (φ s).1 ∈ w.adicCompletionIntegers F := by
  have hle : intV E w ≤ (w.adicCompletionIntegers F).toSubring.comap
      ((RingHom.fst _ _).comp φ.toRingHom) := by
    refine Subring.closure_le.2 ?_
    rintro _ (⟨⟨_, ⟨y, rfl⟩⟩, rfl⟩ | ⟨⟨c, hc⟩, rfl⟩)
    · exact hom_int w (((RingHom.fst _ _).comp φ.toRingHom).comp (inclE (F := F) (w.adicCompletion F))) y
    · show (φ ((1 : E) ⊗ₜ[F] c)).1 ∈ w.adicCompletionIntegers F
      rw [halg]; exact hc
  exact hle hs
end Formalism.MainNotions.Gaps.Loc

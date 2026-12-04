-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.Loc.hom_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:48:52.7675+00:00
-- url     : https://prove2.me/submissions/186ed360-0846-4d3b-88b0-9b3cac18b9a6

import Definitions.hex_ae.hex_d1.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_CompletionIntegersIff
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_25.hex_c3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LocIdFr
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
theorem _root_.solution (w : HeightOneSpectrum (𝓞 F)) (ρ : E →+* w.adicCompletion F) (x : 𝓞 E) :
    ρ (x : E) ∈ w.adicCompletionIntegers F := by
  obtain ⟨P, hP, hP0⟩ := RingOfIntegers.isIntegral_coe x
  have h2 : IsIntegral (w.adicCompletionIntegers F) (ρ (x : E)) := by
    refine ⟨P.map (Int.castRingHom _), hP.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have e : (algebraMap (w.adicCompletionIntegers F) (w.adicCompletion F)).comp (Int.castRingHom _) =
        ρ.comp (algebraMap ℤ E) := RingHom.ext_int _ _
    rw [e, ← Polynomial.hom_eval₂, hP0, map_zero]
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := w.adicCompletionIntegers F)
    (K := w.adicCompletion F)).1 h2
  rw [← hy]; exact y.2
end Formalism.MainNotions.Gaps.Loc

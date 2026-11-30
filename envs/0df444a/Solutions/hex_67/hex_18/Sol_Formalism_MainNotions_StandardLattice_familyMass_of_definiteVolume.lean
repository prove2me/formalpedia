-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.familyMass_of_definiteVolume
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:58:25.583129+00:00
-- url     : https://prove2.me/submissions/2230402c-26b3-42a0-8b64-fcb5ed862c65

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_e4.hex_03.Def_Formalism_GL3MeanSquares_GenusMassVolumeResults
import Definitions.hex_31.hex_8f.Def_Formalism_GL3MeanSquares_GlobalBoundRefinementResults
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_62.hex_ea.Def_Formalism_GL3MeanSquares_FinalB
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Theorems.hex_2f.hex_a2.Thm_Formalism_MainNotions_StandardLattice_volumeMass_of_definiteVolume

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
    (h2 : ∀ x (i : Fm.Ix x), Conclusion2 (Fm.D x i)) (hv : ∀ x (i : Fm.Ix x), DefiniteVolumeEqMass (Fm.D x i)) : DeterminantValueFamily Fm :=
  fun _ _ x i => volumeMass_of_definiteVolume (Fm.D x i) (h2 x i) (hv x i)
end Formalism.MainNotions.StandardLattice

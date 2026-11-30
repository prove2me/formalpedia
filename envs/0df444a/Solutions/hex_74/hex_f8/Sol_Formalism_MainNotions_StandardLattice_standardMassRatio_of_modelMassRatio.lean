-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.standardMassRatio_of_modelMassRatio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T08:02:35.637188+00:00
-- url     : https://prove2.me/submissions/e43c3193-bcec-4b05-8e78-d646dbeadc7e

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
import Theorems.hex_c9.hex_36.Thm_Formalism_MainNotions_StandardLattice_stdForm_symm
import Theorems.hex_cd.hex_70.Thm_Formalism_MainNotions_StandardLattice_stdLat_ortho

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
theorem _root_.solution (h : SiegelMassRatioModels) : SiegelMassRatioCM := by
  intro K _ _ _ hK M hM
  exact h K hK M hM _ _ _ _ _ _ (stdForm_symm K M) (stdForm_symm K (M - 1)) (stdLat_ortho K M) (stdLat_ortho K (M - 1))
end Formalism.MainNotions.StandardLattice

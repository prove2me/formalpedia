-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.levelStatement_of_landherrSmall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:25:22.054737+00:00
-- url     : https://prove2.me/submissions/228a97af-0be7-4fc6-8024-6b0a418d01b6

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
import Theorems.hex_04.hex_e8.Thm_Formalism_MainNotions_StandardLattice_levelStatement_of_classes
import Theorems.hex_6b.hex_c2.Thm_Formalism_MainNotions_StandardLattice_trivialClass_of_landherr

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
theorem _root_.solution (D : D7) (Lv : LevelData D) (C3 : ℝ)
    (hfin : Module.finrank ℚ D.host.E = 2 * D.R.f)
    (hp : Conclusion4p D Lv) (hn : ClassNumberFormula₂ D Lv) (hs : LandherrSmall D) : ThetaChernBoundOfLastLine D Lv C3 :=
  fun h2 h3 h17 => levelStatement_of_classes D Lv C3 hfin hp hn (trivialClass_of_landherr D h2.1 hs) h2 h3 h17
end Formalism.MainNotions.StandardLattice

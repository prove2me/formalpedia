-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.theorem_I_of_two_letter_clauses_contraction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:34:23.882391+00:00
-- url     : https://prove2.me/submissions/bc75c8cc-b0b2-4aa6-af5e-8ccb360fd466

import Definitions.hex_81.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity
import Definitions.hex_ac.hex_45.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_NuOfWtPQCast
import Definitions.hex_3f.hex_53.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudA
import Definitions.hex_86.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudB
import Definitions.hex_a7.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudC
import Definitions.hex_17.hex_50.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudIso
import Definitions.hex_cb.hex_15.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_TheoremIOfTwoLetterClausesContraction
import Theorems.hex_84.hex_7a.Thm_Formalism_MainNotions_flipOneThree_Pf_cloud_maps_of_contraction
import Theorems.hex_6e.hex_d7.Thm_Formalism_MainNotions_flipOneThree_Pf_theorem_I_of_explicit_minor_map
import Theorems.hex_f6.hex_fe.Thm_Formalism_MainNotions_flipOneThree_Pf_tiePsi_of
import Theorems.hex_0f.hex_a7.Thm_Formalism_MainNotions_flipOneThree_Pf_tools_of_admitted_statements


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h1 : ExplicitMapInjective) (h2 : ExplicitMapOntoTwoLetters) (h5 : TwoLetterLatticeGaussInverse) (hQ : ContractionStandardLattice) : SecondPartClosed D := by
  intro hA
  have hT := tools_of_admitted_statements D hA
  have h11 : GradedLatticeStable D := hT.2.2.2.2.2.2.1
  have h13 : TypeDecompositionsCommute D := hT.2.2.2.2.2.2.2.2.1
  have h16 : PairedPathIndependence D := hT.2.2.2.2.2.2.2.2.2.2.2
  exact theorem_I_of_explicit_minor_map D (tiePsi_of D h1 h2 h5 h11.2 h16.1) (cloud_maps_of_contraction hQ h11.1 h11.2 h13.2.1) hA
end Formalism.MainNotions.flipOneThree.Pf

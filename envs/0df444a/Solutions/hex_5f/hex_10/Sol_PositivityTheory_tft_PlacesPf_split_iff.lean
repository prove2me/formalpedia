-- Prove2me | solution 1 for PositivityTheory.tft.PlacesPf.split_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T03:17:06.580795+00:00
-- url     : https://prove2.me/submissions/50a6091b-5853-4b9f-aa69-0dbf091b6a82

import Mathlib
import Definitions.hex_94.hex_c6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_NormCharSplit
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
import Definitions.hex_72.hex_8b.Def_GroundTheory_GlobalFields_TateThesis_DegreeOneDensity
import Definitions.hex_55.hex_29.Def_Development_WeilBound_NonsplitUniqueness_Places
import Theorems.hex_8d.hex_68.Thm_PositivityTheory_tft_PlacesPf_surj_iff_finrank
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_bc.hex_00.Thm_GroundTheory_Global_splitsCompletely_iff_forall_finrank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Module GroundTheory.Global GroundTheory.Global.SemiLocal Topology
open PositivityTheory PositivityTheory.tft PositivityTheory.tft.PlacesPf
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace PositivityTheory.tft.PlacesPf
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) :
    UpperTheory.ConvolutionTheory.GM.Split E v ↔ SplitsCompletely E v := by
  rw [splitsCompletely_iff_forall_finrank]
  exact forall_congr' fun w => surj_iff_finrank v w.1
end PositivityTheory.tft.PlacesPf

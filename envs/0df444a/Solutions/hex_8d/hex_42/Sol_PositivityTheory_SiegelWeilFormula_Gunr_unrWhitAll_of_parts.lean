-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Gunr.unrWhitAll_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:29:59.77929+00:00
-- url     : https://prove2.me/submissions/22ca6c28-5bfb-48fb-b892-105f31cde412

import Definitions.hex_8d.hex_63.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_TraceDual
import Definitions.hex_62.hex_9f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_Assemble
import Theorems.hex_f9.hex_81.Thm_PositivityTheory_SiegelWeilFormula_Gunr_unrWhitX_of_parts
import Theorems.hex_69.hex_28.Thm_PositivityTheory_SiegelWeilFormula_Gunr_unrWhitAll_of_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Gunr
variable {F : Type} [Field F] [NumberField F]
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter
open scoped TensorProduct
namespace PositivityTheory.SiegelWeilFormula.Gunr
theorem _root_.solution (hC : LocC) (hA : AlmostGood) : UnrWhitAll := unrWhitAll_of_X (unrWhitX_of_parts hC hA)
end PositivityTheory.SiegelWeilFormula.Gunr

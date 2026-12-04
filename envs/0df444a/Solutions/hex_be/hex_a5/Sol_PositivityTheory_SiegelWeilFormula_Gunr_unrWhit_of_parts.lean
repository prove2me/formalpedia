-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Gunr.unrWhit_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T19:06:56.648726+00:00
-- url     : https://prove2.me/submissions/613498a0-78d1-45a4-ba64-ace996723749

import Definitions.hex_8d.hex_63.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_TraceDual
import Definitions.hex_62.hex_9f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_Assemble
import Theorems.hex_8d.hex_42.Thm_PositivityTheory_SiegelWeilFormula_Gunr_unrWhitAll_of_parts
import Theorems.hex_3b.hex_c5.Thm_PositivityTheory_SiegelWeilFormula_Gunr_unrWhit_of_all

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
theorem _root_.solution (hC : LocC) (hA : AlmostGood) : UnrWhit := unrWhit_of_all (unrWhitAll_of_parts hC hA)
end PositivityTheory.SiegelWeilFormula.Gunr

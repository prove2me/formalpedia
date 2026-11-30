-- Prove2me | solution 1 for UpperTheory.Esk.LinearTraceLemmas.evl_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:25:20.187896+00:00
-- url     : https://prove2.me/submissions/f122c918-c999-4eb2-ab0d-8d4245f12304

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_4c.hex_d0.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_PfLinTr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open UpperTheory UpperTheory.Esk UpperTheory.Esk.LinearTraceLemmas
variable {A Y : Type} [MeasurableSpace Y] (ν : Measure Y) (V : Submodule ℂ (A → ℂ))
namespace UpperTheory.Esk.LinearTraceLemmas
theorem _root_.solution (a : A) (f : V) : evl V a f = f.1 a := rfl
end UpperTheory.Esk.LinearTraceLemmas

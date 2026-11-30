-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.FockCore.isFockIP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:58:34.58423+00:00
-- url     : https://prove2.me/submissions/3bbf5042-60e1-4585-9b7a-29dc16913887

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_06.hex_af.Def_Lemmata_ProductIdentities_ProdInvZpowMulOfProdZpowEqOne
import Definitions.hex_e7.hex_75.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_THProvA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.BasicNotions.TH
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
variable (p q : ℕ)
variable {p q}
variable (p q)
namespace Formalism.MainNotions.DIV.Inh
namespace FockCore
theorem _root_.solution {p q r s : ℕ} (C : FockCore p q r s) : FockIP C.ι := C.fockIP
end FockCore
end Formalism.MainNotions.DIV.Inh

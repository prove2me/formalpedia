-- Prove2me | solution 1 for GlobalTheory.EtC.LaurentNoeth.sub_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T04:05:06.765373+00:00
-- url     : https://prove2.me/submissions/d0b5b9f1-78cf-4785-95dd-4c7dd053665d

import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_62.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyTwistedFilteredColimitContinuityStatement
import Definitions.hex_bc.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianShFactorStatement
import Definitions.hex_81.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentCohomologyVanishingOfNoetherianHenselian

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.LaurentNoeth
attribute [local instance] Classical.propDecidable
variable {A : Type} [CommRing A]
namespace GlobalTheory.EtC.LaurentNoeth
theorem _root_.solution (u : A) (s : Finset A) : (sub u s).FG := ⟨insert u s, rfl⟩
end GlobalTheory.EtC.LaurentNoeth

-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__newtypes_idempotent_zero_b2441886dc1a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:36:55.707293+00:00
-- url     : https://prove2.me/submissions/2e6542fd-7bc9-4dd9-8869-7ce0b702d06b

import Definitions.hex_b1.hex_12.Def_Formalism_LocalRingCardinality_DataJet
import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_7c.hex_a7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UnitsPowSurjective
import Definitions.hex_92.hex_ae.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExistsTameGen
import Definitions.hex_2c.hex_2c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleNewtypesIdempotentZero
import Theorems.hex_8b.hex_e4.Thm_P2M_Formalism_BasicNotions_Examples__exampleNewtypes_idempotent_zero_cbbd15043f6e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open Formalism.BasicNotions NumberField IsDedekindDomain Polynomial
attribute [local instance] Classical.propDecidable
variable {R : Ranks} (H : Host R) (what₂ : Rows.Data R) (h : NHyp H what₂)
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution (ht htm) (g) : (ntypesT H what₂ h ht htm).e0.coeff g = 0 :=
  exampleNewtypes_idempotent_zero H what₂ h _ _ _ _ _ _ g
end Formalism.BasicNotions.Examples₂

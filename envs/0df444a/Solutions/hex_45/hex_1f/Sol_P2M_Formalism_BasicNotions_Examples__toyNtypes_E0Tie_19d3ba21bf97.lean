-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__toyNtypes_E0Tie_19d3ba21bf97
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:32:59.452842+00:00
-- url     : https://prove2.me/submissions/dcb84777-55fa-41b8-be45-3290e9018306

import Definitions.hex_b1.hex_12.Def_Formalism_LocalRingCardinality_DataJet
import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_7c.hex_a7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UnitsPowSurjective
import Definitions.hex_92.hex_ae.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExistsTameGen
import Definitions.hex_2c.hex_2c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleNewtypesIdempotentZero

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
theorem _root_.solution [∀ μ, Subsingleton (what₂.Amb μ)] [∀ μ j, Subsingleton (what₂.Mt μ j)]
    (ht htm teichC teichC_inj iota iota_inj) :
    (toyNtypes H what₂ h ht htm teichC teichC_inj iota iota_inj).IdempotentMatchesAction :=
  ⟨fun _ => LinearMap.ext fun _ => Subsingleton.elim _ _,
    fun _ _ => LinearMap.ext fun _ => Subsingleton.elim _ _⟩
end Formalism.BasicNotions.Examples₂

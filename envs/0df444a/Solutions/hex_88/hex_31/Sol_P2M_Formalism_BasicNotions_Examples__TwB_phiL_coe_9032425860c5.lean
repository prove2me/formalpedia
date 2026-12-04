-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__TwB_phiL_coe_9032425860c5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:31:37.86771+00:00
-- url     : https://prove2.me/submissions/57f6830e-045c-4117-ad8a-e0bd26211d1a

import Definitions.hex_e5.hex_49.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TwCore
import Definitions.hex_d9.hex_ce.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UrPkgNonempty
import Definitions.hex_0a.hex_e8.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocH
import Definitions.hex_09.hex_b7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocI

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
open NumberField IsDedekindDomain IsLocalRing Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc LB
open Formalism.BasicNotions.Examples₂.TwB
variable {l : ℕ} [hl : Fact l.Prime] {F : Type} [Field F] (LL : FinExt l) (φ : F →+* PadicAlgCl l)
  (hφ : ∀ x, φ x ∈ LL.1)
namespace Formalism.BasicNotions.Examples₂.TwB
theorem _root_.solution (x : F) : ((phiL LL φ hφ x : ↥LL.1) : PadicAlgCl l) = φ x := rfl
end Formalism.BasicNotions.Examples₂.TwB

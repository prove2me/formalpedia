-- Prove2me | solution 1 for GlobalTheory.HypLattice.fg_idealSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:18:08.679134+00:00
-- url     : https://prove2.me/submissions/4ec20ecc-8507-4261-8b05-4f6856d52537

import Mathlib
import Definitions.hex_a2.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FlatSpaceComponents
import Definitions.hex_1d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCHyperbolicExtensionLatticeConjStable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain
open scoped nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HypLattice
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {Y : HSpace E} {ρ : ℕ}
namespace GlobalTheory.HypLattice
theorem _root_.solution (v : Fin ρ → Y.V) (J : Fin ρ → FractionalIdeal (𝓞 E)⁰ E) : (idealSum Y v J).FG :=
  Submodule.fg_iSup _ fun i => (FractionalIdeal.fg_of_isNoetherianRing le_rfl (J i)).map _
end GlobalTheory.HypLattice

-- Prove2me | solution 1 for GlobalTheory.HypLattice.hT_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:31:35.570235+00:00
-- url     : https://prove2.me/submissions/a1ce9590-d1c0-4c36-ac4c-937ef6bf5ad9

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
theorem _root_.solution (Y : HSpace E) (x y : Y.V) : Y.hT x y = star (Y.hT y x) := (Y.herm.eq y x).symm
end GlobalTheory.HypLattice

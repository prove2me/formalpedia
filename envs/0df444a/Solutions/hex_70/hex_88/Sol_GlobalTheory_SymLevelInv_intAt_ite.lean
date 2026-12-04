-- Prove2me | solution 1 for GlobalTheory.SymLevelInv.intAt_ite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:29:04.258351+00:00
-- url     : https://prove2.me/submissions/07427737-5ef8-4cd6-888c-739686d67802

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.SymLevelInv
open Loc LocE
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ)
variable {P q}
namespace GlobalTheory.SymLevelInv
theorem _root_.solution (c : Prop) [Decidable c] : IntAt P (if c then (1 : E) else 0) := by
  split_ifs
  · exact intAt_one P
  · exact intAt_zero P
end GlobalTheory.SymLevelInv

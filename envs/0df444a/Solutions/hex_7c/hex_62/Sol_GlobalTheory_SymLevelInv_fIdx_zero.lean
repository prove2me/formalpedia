-- Prove2me | solution 1 for GlobalTheory.SymLevelInv.fIdx_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:48:53.722761+00:00
-- url     : https://prove2.me/submissions/d5443748-8ca6-4987-9323-3fd2722c14a7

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
omit [NumberField E] [StarRing E]
namespace GlobalTheory.SymLevelInv
theorem _root_.solution (k₀ n s : ℕ) : fIdx k₀ 0 n s = s := by
  unfold fIdx; split_ifs <;> omega
end GlobalTheory.SymLevelInv

-- Prove2me | solution 1 for UnipMove.sMajXZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:22:06.53239+00:00
-- url     : https://prove2.me/submissions/fa2d3714-415b-4295-8cb0-8bdfc1a3943c

import Definitions.hex_0c.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_UnipotentMoves_BotMulVecExt
import Definitions.hex_c9.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SignTypeCancelIdentity
import Definitions.hex_c5.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_UnipotentMoves_DotAddRight
import Theorems.hex_e9.hex_91.Thm_P2M_UnipMove_MajH_maj_xZ__98ceb695f601

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UnipMove
open ReciprocityTheory.ChartRestriction.G.FD NumberField
namespace UnipMove
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] : SMajXZ E := by
  intro r X x hx ho ρ hρ0 hρ Z hZ τ v
  exact MajH.maj_xZ' X hx ho hρ0 hρ hZ τ v
end UnipMove

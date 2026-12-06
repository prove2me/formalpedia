-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.K.weil_deligne_restriction_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:00:23.517982+00:00
-- url     : https://prove2.me/submissions/12e60fd2-4bea-4595-b4a3-94d33900c672

import Mathlib
import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_07.hex_72.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_WeilDeligneRestriction
import Theorems.hex_54.hex_e7.Thm_PositivityTheory_Pf1_CLGD_K_WeilDeligneRestriction_isWDOf_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module IsNilpotent
open GlobalTheory.WeilDeligne PositivityTheory.Pf1.CLGD.DescRes
open scoped Pointwise
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K
namespace PositivityTheory.Pf1.CLGD.K
theorem _root_.solution : K5 := by
  intro E Ω _ _ _ _ _ X l a _ ι r _ A w h w' h' hl x hx
  exact WeilDeligneRestriction.isWDOf_res h h' hl ι r hx
end PositivityTheory.Pf1.CLGD.K

-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.r_Gterm_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:41:08.667124+00:00
-- url     : https://prove2.me/submissions/c9d0b860-e6d3-4daf-a4eb-b0441a877e2e

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_7d.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PairTermsOfFlagRigidity
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Lat Module
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {C' Cl Cg cb Cu cT CT C0 : ℝ}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {u : D.what₂.Word} (t : D.s.Term u u) (h : Gval (X.fl t) (X.fl' t) = 0) : D.s.Gterm t = 0 := by
  have := X.G_eq t
  rw [h] at this
  exact (map_eq_zero (algebraMap D.host.F D.host.E)).1 this
end Formalism.MainNotions.BridgeLemma

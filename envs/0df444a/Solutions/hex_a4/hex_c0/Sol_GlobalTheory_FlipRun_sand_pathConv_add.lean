-- Prove2me | solution 1 for GlobalTheory.FlipRun.sand_pathConv_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:51:35.744699+00:00
-- url     : https://prove2.me/submissions/5c0e7e87-a600-4fe2-bcd6-dc3adc3a31d0

import Mathlib
import Definitions.hex_c9.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PathArgsOfNotMem
import Definitions.hex_8c.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SandwichedFlipRouteThroughSmallEqInvConstRouteBi
import Theorems.hex_e4.hex_91.Thm_GlobalTheory_FlipRun_sand_liftConv_add
import Theorems.hex_5a.hex_6c.Thm_GlobalTheory_FunObj_pathLift_add
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.FlipRun
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.FlipRun
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
variable (W : G.Weil) (M : Vol G)
namespace GlobalTheory.FlipRun
theorem _root_.solution {X : Node} {F F' : Fn G X} : ∀ {Y : Node} (p : Path T X Y) (d : PureT G p),
    PathConv W M p d F → PathConv W M p d F' → PathConv W M p d (F + F')
  | _, .nil, _, _, _ => trivial
  | _, .snoc a p, d, h, h' => ⟨solution p d.1 h.1 h'.1, by
      rw [pathLift_add W M p d.1 h.1 h'.1]; exact sand_liftConv_add W M h.2 h'.2⟩
end GlobalTheory.FlipRun

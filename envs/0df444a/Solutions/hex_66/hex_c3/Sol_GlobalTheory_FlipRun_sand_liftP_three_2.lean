-- Prove2me | solution 2 for GlobalTheory.FlipRun.sand_liftP_three
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T14:09:30.737916+00:00
-- url     : https://prove2.me/submissions/1a3b343e-7252-4b4b-a5fe-ac28859a5c33

import Mathlib
import Definitions.hex_c9.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PathArgsOfNotMem
import Definitions.hex_8c.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SandwichedFlipRouteThroughSmallEqInvConstRouteBi
import Theorems.hex_2d.hex_5e.Thm_GlobalTheory_FlipRun_sand_restrictPol_comp
import Theorems.hex_1b.hex_cc.Thm_GlobalTheory_FlipRun_sand_zip_append
import Theorems.hex_09.hex_9b.Thm_GlobalTheory_FunObj_pathLift_comp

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
open scoped TensorProduct
theorem solution (W : G.Weil) (M : Vol G) (P : PolE G) {X Y Z U : Node} (A : Path T X Y) (r : Path T Y Z)
    (B' : Path T Z U) (α : PureT G A) (d : PureT G r) (β : PureT G B') (F : Fn G X) :
    liftP W M ((A.comp r).comp B') (Path.Fam.zip (fun a (f : Sch G a) Q => W.fock a.pair f Q) ((α.append d).append β) (restrictPol P ((A.comp r).comp B'))) F =
      liftP W M B' (Path.Fam.zip (fun a (f : Sch G a) Q => W.fock a.pair f Q) β (restrictPol P B'))
        (liftP W M r (Path.Fam.zip (fun a (f : Sch G a) Q => W.fock a.pair f Q) d (restrictPol P r)) (liftP W M A (Path.Fam.zip (fun a (f : Sch G a) Q => W.fock a.pair f Q) α (restrictPol P A)) F)) := by
  rw [sand_restrictPol_comp, sand_restrictPol_comp, sand_zip_append, sand_zip_append, pathLift_comp, pathLift_comp]

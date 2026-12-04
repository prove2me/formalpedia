-- Prove2me | solution 1 for GlobalTheory.FunObj.CosSB.isSmall_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:50:51.197684+00:00
-- url     : https://prove2.me/submissions/4fc6ed15-dbe6-4db6-b6d3-fa278770d332

import Mathlib
import Definitions.hex_5f.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSBArgs
import Definitions.hex_cd.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorSmallCosetHalfIsSchwartzBruhat
import Theorems.hex_90.hex_f0.Thm_GlobalTheory_FunObj_CosSB_frAt_sub
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory ValuativeRel
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.CosSB
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV GlobalTheory.LatVac
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {D : D7}
variable {a b : ℕ}
namespace GlobalTheory.FunObj.CosSB
theorem _root_.solution {P : Finset (Pl D.host.E)} {β' : GL (Fin b) (Lev.EAf D)} {β : GL (Fin a) (Lev.EAf D)} {n : ℤ}
    {x y : Mx D b a} (hx : IsSmall P β' β n x) (hy : IsSmall P β' β n y) : IsSmall P β' β n (x - y) :=
  fun w hw i j => by
    rw [frAt_sub, Matrix.sub_apply]
    exact Valuation.map_sub_le _ (hx w hw i j) (hy w hw i j)
end GlobalTheory.FunObj.CosSB

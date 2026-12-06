-- Prove2me | solution 1 for GlobalTheory.FlipRun.sliceB_setA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:39:23.588699+00:00
-- url     : https://prove2.me/submissions/9c370b7d-0d08-4dfe-865d-b655e736378d

import Mathlib
import Definitions.hex_c9.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PathArgsOfNotMem
import Definitions.hex_ec.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TotalTensorThetaLiftEqOfSchwartzEqStatement
import Definitions.hex_d6.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SandwichedFlipRouteThroughSmallEqInvConstRouteBiStatement
import Definitions.hex_60.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsClassSumSchwartzProductsGridPathStatement
import Definitions.hex_95.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridSquareFlipSmallRouteEqInvSmulBigRoute
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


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
open GlobalTheory.SplitFlip Matrix
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {Γ : Grid k}
variable {ϖ : kˣ} {e : ℕ} {γ : List Edge} {S : Γ.Args → ℂ}
namespace GlobalTheory.FlipRun
theorem _root_.solution (hS : Γ.IsTensor ϖ e γ S) {i j : ℕ} (h1 : Edge.ex i (j + 1) ∉ γ) (h2 : Edge.theta (i + 1) j ∉ γ)
    (x : Γ.Args) (Y : Matrix (Fin (Γ.rank (i + 1, j + 1))) (Γ.Cols i j) k) :
    Γ.sliceB i j S (setA i j x Y) = Γ.sliceB i j S x := by
  funext Z
  refine hS.1 fun b hb => ?_
  have a1 : b ≠ .ex i (j + 1) := fun h => h1 (h ▸ hb)
  have a2 : b ≠ .theta (i + 1) j := fun h => h2 (h ▸ hb)
  by_cases hb : b = .ex i j
  · subst hb; rw [Function.update_self, Function.update_self]
  · by_cases hb' : b = .theta i j
    · subst hb'; rw [Function.update_of_ne hb, Function.update_of_ne hb, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hb, Function.update_of_ne hb, Function.update_of_ne hb', Function.update_of_ne hb', setA,
        Function.update_of_ne a2, Function.update_of_ne a1]
end GlobalTheory.FlipRun

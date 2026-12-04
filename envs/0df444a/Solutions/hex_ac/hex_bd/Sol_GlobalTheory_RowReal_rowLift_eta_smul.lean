-- Prove2me | solution 1 for GlobalTheory.RowReal.rowLift_eta_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:31:22.081903+00:00
-- url     : https://prove2.me/submissions/c1620cca-91ca-467e-8020-e56405102629

import Mathlib
import Definitions.hex_33.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DefPerEqGenPer
import Definitions.hex_0a.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GenPerMultilinear
import Theorems.hex_75.hex_e0.Thm_GlobalTheory_RowReal_formGen_smul
import Theorems.hex_78.hex_8e.Thm_GlobalTheory_FunObj_pathLift_smul
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.RowReal
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowReal
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} (ch : Choice R)
  (t : T) (a : Fin ch.n) (M : Vol ch.G) (d : PureDat ch.G t) (y : (R.HX t).H)
namespace GlobalTheory.RowReal
theorem _root_.solution (Q2 : PolRow ch.G) (c : ℂ) η :
    rowLift ch t M d y Q2 (c • η) = c • rowLift ch t M d y Q2 η := by
  unfold rowLift
  rw [formGen_smul]
  exact pathLift_smul ch.W M _ _ _ _
end GlobalTheory.RowReal

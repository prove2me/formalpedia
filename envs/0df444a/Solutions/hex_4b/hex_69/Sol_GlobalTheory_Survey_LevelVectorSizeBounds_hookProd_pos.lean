-- Prove2me | solution 1 for GlobalTheory.Survey.LevelVectorSizeBounds.hookProd_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:18:42.90807+00:00
-- url     : https://prove2.me/submissions/c07b75ce-0d76-4a47-8b7b-62c443fb983a

import Mathlib
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TwistedLevelValues
import Definitions.hex_2f.hex_ef.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LiftFormsMainTerm
import Definitions.hex_91.hex_68.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_LevelVectorSizeBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.LevelVectorSizeBounds
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.Survey.LevelVectorSizeBounds
theorem _root_.solution (μ : YoungDiagram) : 0 < Formalism.LatticeIndexTer.hookProd μ := by
  unfold Formalism.LatticeIndexTer.hookProd
  refine Finset.prod_pos fun x hx => ?_
  have hx' : (x.1, x.2) ∈ μ := hx
  have a := YoungDiagram.mem_iff_lt_rowLen.1 hx'
  have b := YoungDiagram.mem_iff_lt_colLen.1 hx'
  omega
end GlobalTheory.Survey.LevelVectorSizeBounds

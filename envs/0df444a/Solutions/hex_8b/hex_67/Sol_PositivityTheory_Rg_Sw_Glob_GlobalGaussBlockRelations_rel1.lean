-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.GlobalGaussBlockRelations.rel1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:05:42.783276+00:00
-- url     : https://prove2.me/submissions/b98ebb8b-f9c8-410e-a236-7883e6dd9863

import Definitions.hex_72.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocRedField
import Definitions.hex_36.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_SiegelParabolicUnnMatrixBlockUpperTriangular
import Theorems.hex_40.hex_f1.Thm_GlobalTheory_StdUnn_Model_JR_Jst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn GlobalTheory.StdUnn.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.GlobalGaussBlockRelations
variable {D : D7} {n : ℕ}
namespace PositivityTheory.Rg.Sw.Glob.GlobalGaussBlockRelations
theorem _root_.solution (g : G D n) : adj (mat g) * blk4 0 1 (-1) 0 * mat g = blk4 0 1 (-1) 0 := by
  have h : adj (mat g) * JR (AF D.host.F) (Jst D n) * mat g = JR (AF D.host.F) (Jst D n) := g.2
  rwa [JR_Jst] at h
end PositivityTheory.Rg.Sw.Glob.GlobalGaussBlockRelations

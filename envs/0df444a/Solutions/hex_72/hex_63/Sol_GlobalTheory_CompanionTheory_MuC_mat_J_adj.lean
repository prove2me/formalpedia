-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MuC.mat_J_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:38:52.759771+00:00
-- url     : https://prove2.me/submissions/804b8caa-ed79-485c-8652-ae0516ba2a1e

import Mathlib
import Definitions.hex_9f.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InCell
import Definitions.hex_fc.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryUnnSubgroupEqTopOfLeviUnipotentWeyl
import Definitions.hex_af.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardSymplecticFormSqNegOne
import Theorems.hex_f8.hex_1f.Thm_GlobalTheory_CompanionTheory_MuC_standard_symplectic_form_sq_neg_one
import Theorems.hex_0f.hex_1c.Thm_GlobalTheory_CompanionTheory_MuC_flip_J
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
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L GlobalTheory.CompanionTheory.MuC
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open IsDedekindDomain NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MuC
open GlobalTheory.StdUnn.Gen GlobalTheory.StdUnn.Model
variable {D : D7} {p : ℕ}
namespace GlobalTheory.CompanionTheory.MuC
theorem _root_.solution (g : G D p) :
    mat g * blk4 0 1 (-1) 0 * adj (mat g) = (blk4 0 1 (-1) 0 : Mx D (p + p) (p + p)) := by
  have h : adj (mat g) * JR (AF D.host.F) (Jst D p) * mat g = JR (AF D.host.F) (Jst D p) := g.2
  rw [JR_Jst] at h
  exact flip_J h standard_symplectic_form_sq_neg_one
end GlobalTheory.CompanionTheory.MuC

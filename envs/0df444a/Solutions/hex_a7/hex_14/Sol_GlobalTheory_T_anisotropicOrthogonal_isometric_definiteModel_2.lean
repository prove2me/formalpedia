-- Prove2me | solution 2 for GlobalTheory.T.anisotropicOrthogonal_isometric_definiteModel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T22:22:27.215764+00:00
-- url     : https://prove2.me/submissions/7996877d-c04a-47e3-b04b-2cf7c4147c7e

import Mathlib
import Definitions.hex_33.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AnisotropicOrthogonalIsometricDefiniteModel
import Mathlib
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HbApply
import Definitions.hex_c8.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AnisotropicOrthogonalIsometricDefiniteModelStatement
import Theorems.hex_17.hex_f5.Thm_GlobalTheory_RowsOrb_ub_equiv_model


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (W : Submodule D.host.E (VS D).V) (HW : Formalism.HermitianLatticeCounting.S6.HermSpace D.host.E W), GlobalTheory.DegAsm.IsEmb (GlobalTheory.TypeAsm.F0 X u) HW W.subtype → ∃ e : GlobalTheory.RowsOrb.Ub X u ≃ₗ[D.host.E] W, (∀ x y, HW.B.flip (e x) (e y) = GlobalTheory.RowsOrb.hU X u x y) ∧ ∀ x : GlobalTheory.RowsOrb.Ub X u, ((e x : W) : (VS D).V) - ((x : GlobalTheory.RowsOrb.Wb X) : (VS D).V) ∈ (GlobalTheory.TypeAsm.F0 X u).X := by
  first | exact @GlobalTheory.RowsOrb.ub_equiv_model | exact GlobalTheory.RowsOrb.ub_equiv_model | (intros; apply GlobalTheory.RowsOrb.ub_equiv_model <;> assumption)
end _root_.GlobalTheory.T

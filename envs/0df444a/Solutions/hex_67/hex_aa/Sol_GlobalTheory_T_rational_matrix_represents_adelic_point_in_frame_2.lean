-- Prove2me | solution 2 for GlobalTheory.T.rational_matrix_represents_adelic_point_in_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T23:25:36.821712+00:00
-- url     : https://prove2.me/submissions/6ceb4a57-b09c-4d7c-88cf-44fc2ce45ece

import Mathlib
import Definitions.hex_63.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalMatrixRepresentsAdelicPointInFrame
import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_6c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnWittFrameBasisBlockGramStatement
import Definitions.hex_f4.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryStabiliserOrthogonalSummand
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_a0.hex_36.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianFrameExistence_Transfer
import Definitions.hex_08.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalMatrixRepresentsAdelicPointInFrameStatement
import Theorems.hex_cc.hex_c1.Thm_GlobalTheory_St_repF_of_rational


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (X : HidaSetting D) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V) (ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F), IsAdeleIso X ιA → ∀ (h : X.B.I.Gf) (γ₀ : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) (y₀ : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) X.B.I.E), X.B.I.fmat h = γ₀.map (Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F)) → (∀ j, γ₀ *ᵥ X.crd (qFr wt j) = ∑ i, y₀ i j • X.crd (qFr wt i)) → ∀ y : Formalism.UG.UPts (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F), y.1.1 = (y₀.map X.ιE).map (Formalism.UG.inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) → RepF X wt ιA h y := by
  first | exact @GlobalTheory.St.repF_of_rational | exact GlobalTheory.St.repF_of_rational | (intros; apply GlobalTheory.St.repF_of_rational <;> assumption)
end _root_.GlobalTheory.T

-- Prove2me | solution 1 for GlobalTheory.FlatRigidity.differentiableOn_thF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T15:12:42.111156+00:00
-- url     : https://prove2.me/submissions/6245fba7-5767-4e20-ac48-05c9b3b3c3e5

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_05.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimitiveClosedOneFormStatement
import Definitions.hex_6c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluriharmonicIsRealPartHolomorphicStatement
import Definitions.hex_a5.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplyConnectedCoverStatement
import Definitions.hex_90.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMetricTranslationInvariantStatement
import Definitions.hex_43.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMetricChernFlatAltBis
import Definitions.hex_fd.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcSubOfContDiffOnStatement
import Definitions.hex_6a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCharacterEqExpRiemannFormStatement
import Definitions.hex_3c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapRigidity
import Theorems.hex_86.hex_98.Thm_GlobalTheory_FlatRigidity_diff_entries
import Theorems.hex_f0.hex_c4.Thm_GlobalTheory_PrimLift_Etale_proj_mk
import Theorems.hex_04.hex_47.Thm_GlobalTheory_PrimLift_Etale_val_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.PrimLift.Etale.proj_mk
attribute [local simp] GlobalTheory.PrimLift.Etale.val_mk



set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlatRigidity
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace GlobalTheory.FlatRigidity
theorem _root_.solution {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
    (hτ : IsPeriodMap B τ) (x : Fl g) : DifferentiableOn ℂ (thF τ x) (cov B g) := by
  have hd := diff_entries hτ (g := g)
  unfold thF
  simp only [thetaExp, dotProduct, Matrix.vecMul, div_eq_mul_inv]
  have hz : ∀ i, DifferentiableOn ℂ (fun P : Pt E g => P.2 i) (cov B g) := fun i =>
    Differentiable.differentiableOn (by fun_prop)
  exact DifferentiableOn.cexp (DifferentiableOn.const_mul (DifferentiableOn.sub
    (DifferentiableOn.mul_const (DifferentiableOn.neg (DifferentiableOn.fun_sum fun i _ =>
      DifferentiableOn.mul_const (DifferentiableOn.fun_sum fun k _ =>
        (hd k i).const_mul _) _)) _)
    (DifferentiableOn.fun_sum fun i _ => (hz i).const_mul _)) _)
end GlobalTheory.FlatRigidity

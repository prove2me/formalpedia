-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Gauge.NablaConj.genProd_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:02:02.31224+00:00
-- url     : https://prove2.me/submissions/58083ee6-05bb-4df5-8d2d-fb9d8fd33456

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp
import Definitions.hex_50.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapMoebiusDenomUnit
import Definitions.hex_bd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapContraction
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapWedgeCompat
import Definitions.hex_5d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReframeVerticalDerivative
import Definitions.hex_b7.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivReframeHorizontalStatement
import Definitions.hex_2f.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MoebImaginaryPartTransformStatement
import Definitions.hex_c6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaGaugeReframeCompat
import Theorems.hex_ff.hex_dd.Thm_GlobalTheory_TorsionForm_Gauge_NablaConj_der_wedgeVec
import Theorems.hex_d2.hex_ee.Thm_GlobalTheory_TorsionForm_Gauge_NablaConj_der_empty
import Theorems.hex_20.hex_35.Thm_GlobalTheory_TorsionForm_Gauge_NablaConj_wedgeVec_fderiv
import Theorems.hex_7c.hex_ed.Thm_GlobalTheory_ExtFunctor_genProd_empty
import Theorems.hex_9d.hex_a3.Thm_GlobalTheory_ExtFunctor_genProd_insert_min


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge GlobalTheory.TorsionForm.Gauge.NablaConj
open GlobalTheory.ExtFunctor GlobalTheory.TorsionForm.FrameContr
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}
namespace GlobalTheory.TorsionForm.Gauge.NablaConj
theorem _root_.solution (ψ : V → Matrix (Fin m) (Fin m) ℂ) (b : V)
    (hψ : ∀ i k, DifferentiableAt ℝ (fun b' => ψ b' i k) b) (v : V) (M : Matrix (Fin m) (Fin m) ℂ)
    (hM : mder ψ b v = ψ b * M) (S : Finset (Fin m)) :
    DifferentiableAt ℝ (fun b' => genProd (ψ b') S) b ∧
      fderiv ℝ (fun b' => genProd (ψ b') S) b v = der M (genProd (ψ b) S) := by
  refine Finset.induction_on_min S ?_ ?_
  · simp only [genProd_empty, der_empty]; simp
  · intro a T hmin ih
    simp only [genProd_insert_min _ hmin]
    obtain ⟨h1, h2⟩ := wedgeVec_fderiv (fun b' => ψ b' a) (fun b' => genProd (ψ b') T) b (hψ a) ih.1
    refine ⟨h1, ?_⟩
    have e : (fun k => fderiv ℝ (fun b' => ψ b' a k) b v) = ψ b a ᵥ* M := by
      funext k
      have := congrFun (congrFun hM a) k
      simpa [mder, Matrix.mul_apply, Matrix.vecMul, dotProduct] using this
    rw [h2, ih.2, der_wedgeVec, e]
end GlobalTheory.TorsionForm.Gauge.NablaConj

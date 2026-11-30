-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FcConcT.rR_mul_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:33:58.44228+00:00
-- url     : https://prove2.me/submissions/b05dc7a7-a13a-46df-8b1a-e4f79fec9c07

import Mathlib
import Definitions.hex_65.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosureOperatorFacts
import Definitions.hex_b0.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConcentrationTimeBound
import Theorems.hex_49.hex_e6.Thm_GlobalTheory_CompanionTheory_FcConcT_sob_memLp
import Theorems.hex_28.hex_1b.Thm_GlobalTheory_CompanionTheory_FcConcT_sob_transl
import Theorems.hex_42.hex_66.Thm_GlobalTheory_CompanionTheory_FcCls_cls_congr
import Theorems.hex_6d.hex_64.Thm_GlobalTheory_CompanionTheory_FcCls_rR_cls


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FcConcT
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open GlobalTheory.CompanionTheory.FcCls
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} [MeasurableSpace (G n)] [BorelSpace (G n)] {μ : Measure (G n)} [μ.IsHaarMeasure]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
namespace GlobalTheory.CompanionTheory.FcConcT
theorem _root_.solution (hLg : LgFacts) (hU : Unimod) (hR : RCalc) (hOps : SobOps) (hCpt : CptSob)
    (hDn : Dense {x : Lp V 2 μ | ∃ f : Mat n → V, ContDiffOn ℝ ∞ f (GLs n) ∧ Cpt f ∧ cls μ f = x})
    (h : G n) (x : Lp V 2 μ) : rR μ V h (rR μ V h⁻¹ x) = x := by
  have hfun : (fun x : Lp V 2 μ => rR μ V h (rR μ V h⁻¹ x)) = fun x => x := by
    refine Continuous.ext_on hDn (by fun_prop) continuous_id ?_
    rintro _ ⟨f, hc, hp, rfl⟩
    have hf : Sob μ f := (hCpt n μ V hLg hR f hc hp).1
    have hf' := (sob_transl hLg hU hR hOps h⁻¹ hf).1
    change rR μ V h (rR μ V h⁻¹ (cls μ f)) = cls μ f
    rw [rR_cls μ hU h⁻¹ (sob_memLp hf), rR_cls μ hU h (sob_memLp hf')]
    exact cls_congr μ fun g _ => congrArg f (Units.mul_inv_cancel_right g h)
  exact congrFun hfun x
end GlobalTheory.CompanionTheory.FcConcT

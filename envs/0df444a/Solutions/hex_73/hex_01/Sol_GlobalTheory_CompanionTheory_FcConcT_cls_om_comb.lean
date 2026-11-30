-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FcConcT.cls_om_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:33:40.60782+00:00
-- url     : https://prove2.me/submissions/b330851c-3b3d-4708-92ad-36b46d62b658

import Mathlib
import Definitions.hex_65.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosureOperatorFacts
import Definitions.hex_b0.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConcentrationTimeBound
import Theorems.hex_49.hex_e6.Thm_GlobalTheory_CompanionTheory_FcConcT_sob_memLp
import Theorems.hex_3e.hex_4b.Thm_GlobalTheory_CompanionTheory_FcCls_cls_add_smul
import Theorems.hex_42.hex_66.Thm_GlobalTheory_CompanionTheory_FcCls_cls_congr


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
theorem _root_.solution (hLg : LgFacts) (hU : Unimod) (hR : RCalc) (hOps : SobOps) (a : ℂ)
    {f f' : Mat n → V} (hf : Sob μ f) (hf' : Sob μ f') :
    cls μ (Om (a • f + f')) = a • cls μ (Om f) + cls μ (Om f') := by
  have e : cls μ (Om (a • f + f')) = cls μ (a • Om f + Om f') :=
    cls_congr μ ((hOps n μ V hLg hU hR f hf).2.2.2.1 a f' hf').2
  rw [e, cls_add_smul μ a (sob_memLp (hOps n μ V hLg hU hR f hf).1)
    (sob_memLp (hOps n μ V hLg hU hR f' hf').1)]
end GlobalTheory.CompanionTheory.FcConcT

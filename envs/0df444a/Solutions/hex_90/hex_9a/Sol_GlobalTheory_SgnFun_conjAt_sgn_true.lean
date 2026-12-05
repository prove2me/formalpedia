-- Prove2me | solution 1 for GlobalTheory.SgnFun.conjAt_sgn_true
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:01:34.143575+00:00
-- url     : https://prove2.me/submissions/054564f7-eda7-40f2-bfe7-228d2ece49f1

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_97.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SignedUnitaryGroupCompatStatement
import Definitions.hex_ea.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AutomorphicCuspFormsHermitianSpaceSignTwist
import Theorems.hex_72.hex_fb.Thm_GlobalTheory_SgnFun_gramAt_sgn_true
import Theorems.hex_3c.hex_3d.Thm_GlobalTheory_SgnFun_inv_neg_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.SgnFun
variable {D : D7}
theorem solution (V : HSp D) (τ : D.what₂.Tau) (Z : Matrix (Fin V.rank) (Fin V.rank) ℂ) :
    conjAt (sgn true V) τ Z = conjAt V τ Z := by
  unfold conjAt
  rw [gramAt_sgn_true, inv_neg_sq]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]

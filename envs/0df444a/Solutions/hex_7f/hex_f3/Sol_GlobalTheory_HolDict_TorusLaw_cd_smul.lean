-- Prove2me | solution 1 for GlobalTheory.HolDict.TorusLaw.cd_smul
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T17:36:39.195907+00:00
-- url     : https://prove2.me/submissions/6d1fa18b-d32e-4780-a2a0-88a5adaa5e38

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_6d.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusLawOfKilled
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.TorusLaw
variable {n : ℕ}
theorem solution (x : Mt n) (c : ℂ) (v : Fin n → ℂ) : c • cd x v = cd x (c • v) := by
  unfold cd
  rw [Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]

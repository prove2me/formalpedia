-- Prove2me | solution 1 for GlobalTheory.TopExt.split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:45:32.07543+00:00
-- url     : https://prove2.me/submissions/f903cc65-f9a9-4298-a7d4-cb82464a8c61

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_1e.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridTopVertexFramePointTransportLattice
import Theorems.hex_21.hex_0b.Thm_GlobalTheory_TopExt_prj_emb
import Theorems.hex_8c.hex_a7.Thm_GlobalTheory_TopExt_orthogonalSumProjection_mul_auxiliary
import Theorems.hex_48.hex_21.Thm_GlobalTheory_TopExt_coefficient_mul_a_eq_one
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TopExt
open Formalism.UG GlobalTheory.AutFunCounterexample
variable {D : D7} {A B : HSp D}
local notation "σ" => (D.sp.cm.sig : D.host.E →+* D.host.E)
namespace GlobalTheory.TopExt
theorem _root_.solution (d : HermitianOrthogonalExtensionData A B 1 1) : emb d * prj d + d.a * crd d = 1 := by
  have e : Fin A.rank ⊕ Fin 1 ≃ Fin B.rank := finSumFinEquiv.trans (finCongr d.rank)
  have h : (Matrix.fromRows (prj d) (crd d)) * (Matrix.fromCols (emb d) d.a) = 1 := by
    rw [Matrix.fromRows_mul_fromCols, prj_emb, orthogonalSumProjection_mul_auxiliary, crd_emb, coefficient_mul_a_eq_one, Matrix.fromBlocks_one]
  have := (Matrix.mul_eq_one_comm_of_equiv e).1 h
  rwa [Matrix.fromCols_mul_fromRows] at this
end GlobalTheory.TopExt

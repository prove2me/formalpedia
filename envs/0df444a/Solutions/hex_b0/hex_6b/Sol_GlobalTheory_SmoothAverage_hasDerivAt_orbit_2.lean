-- Prove2me | solution 2 for GlobalTheory.SmoothAverage.hasDerivAt_orbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T19:44:36.252216+00:00
-- url     : https://prove2.me/submissions/d8fb15e0-453c-4d73-8704-8e275f939f1a

import Mathlib
import Definitions.hex_75.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteSupport
import Definitions.hex_50.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothVectorWordActionContinuous
import Definitions.hex_e8.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DerivedActionSmoothVectorRealLinear
import Definitions.hex_d3.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SobolevContinuousFormSumLieWordInner
import Definitions.hex_40.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVectorsSubspaceStableSobolevFormDeriv
import Definitions.hex_34.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOfContinuous
import Theorems.hex_5b.hex_ff.Thm_GlobalTheory_Ker_ScalarProduct_BM_add_smul
import Theorems.hex_be.hex_15.Thm_GlobalTheory_MultMem_LinOn_add_smul
import Theorems.hex_72.hex_89.Thm_GlobalTheory_SmVec_exp_mem_UH
import Theorems.hex_48.hex_e9.Thm_GlobalTheory_SmVec_hasDerivAt_dRep
import Theorems.hex_f0.hex_f6.Thm_GlobalTheory_SmVec_rep_mul
import Theorems.hex_50.hex_6d.Thm_GlobalTheory_SmoothAutCheck_exp_mem_UH
import Theorems.hex_64.hex_a9.Thm_GlobalTheory_SmoothForms_exp_mem_UH
import Theorems.hex_0f.hex_ee.Thm_GlobalTheory_UnitarySmVec_hasDerivAt_dRep
import Theorems.hex_81.hex_b2.Thm_GlobalTheory_UnitarySmVec_pr_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.S Formalism.L2.Theta Formalism.QuantumDeterminants Matrix GlobalTheory.SmVec GlobalTheory.SmVec.WordCont MeasureTheory Filter Asymptotics
open GlobalTheory.UnitarySmVec (pr pr_zero pr_succ pr_conj)
open scoped ContDiff InnerProductSpace Topology
open GlobalTheory GlobalTheory.SmoothAverage
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Matrix (Fin n) (Fin n) ℂ} {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace GlobalTheory.SmoothAverage
theorem _root_.solution (hG : IsUnit G) (hπ : IsURepOn (UH G) π) {u : H} (hu : u ∈ smSub G π)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ lieG G) (t : ℝ) :
    HasDerivAt (fun s : ℝ => π (NormedSpace.exp (s • X)) u) (π (NormedSpace.exp (t • X)) (dRep π X u)) t := by
  have a1 := ((π (NormedSpace.exp (t • X))).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_dRep hu hX)
  rw [← sub_self t] at a1
  refine (a1.comp_sub_const t t).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  show _ = π _ (π _ u)
  rw [← rep_mul hπ (exp_mem_UH hG hX _) (exp_mem_UH hG hX _),
    ← Matrix.exp_add_of_commute _ _ (((Commute.refl X).smul_left _).smul_right _), ← add_smul, add_sub_cancel]
end GlobalTheory.SmoothAverage

-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.adj_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:08:17.148926+00:00
-- url     : https://prove2.me/submissions/f0794681-7ef8-41b5-8826-defcf5dd5724

import Definitions.hex_d0.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_FockSelfImEqZero
import Definitions.hex_e0.hex_49.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingNormalisedOfAdjoint
import Theorems.hex_cb.hex_5e.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_natW_anti
import Theorems.hex_8f.hex_c4.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_detShift_nonneg
import Theorems.hex_63.hex_92.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_sgNat_eq
import Theorems.hex_6c.hex_f3.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_twist_facts
import Theorems.hex_66.hex_15.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_rowAct_dpow
import Theorems.hex_e5.hex_d4.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_eq_of_fock
import Theorems.hex_58.hex_24.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_extM_map_star
import Theorems.hex_8b.hex_89.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_det_map_star
import Theorems.hex_c5.hex_91.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_detPow_eq
import Theorems.hex_76.hex_34.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_delSq_rowAct
import Theorems.hex_e5.hex_c4.Thm_Formalism_GradedWeylDivisibility_dualWeylRowStable
import Theorems.hex_0e.hex_98.Thm_Formalism_GradedWeylDivisibility_fockRowAdj
import Theorems.hex_44.hex_78.Thm_Formalism_GradedWeylDivisibility_weylLeDual
import Theorems.hex_5c.hex_e4.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_blockMat_eq_extM
import Theorems.hex_4c.hex_c9.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_rowAct_rename
import Theorems.hex_15.hex_97.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_sqAct_of_last_zero
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.MainNotions.flipTwoThree
open Formalism.REAL (fockF)
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution {n : ℕ} (lt : DomWeight (n + 1)) (sg : DomWeight n) (h0 : lt.w (Fin.last n) = 0)
    (hI : Interlace lt sg)
    (io : ↥(dualWeyl ℂ n n (sgNat sg)) →ₗ[ℂ] MvPolynomial (Fin (n + 1) × Fin n) ℂ)
    (hio2 : ∀ (g : Matrix (Fin n) (Fin n) ℂ) (f f' : ↥(dualWeyl ℂ n n (sgNat sg))),
        (f' : MvPolynomial (Fin n × Fin n) ℂ) = rowAct ℂ g (f : MvPolynomial (Fin n × Fin n) ℂ) →
          io f' = rowAct ℂ (Formalism.BranchingDeterminantCap.extM ℂ g) (io f))
    (P0 : MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ →ₗ[ℂ] MvPolynomial (Fin n × Fin n) ℂ)
    (hP0V : ∀ F, P0 F ∈ delSq ℂ n sg)
    (hP0 : ∀ F v (hv : v ∈ delSq ℂ n sg) (hy : dpow n sg.detShift.toNat * v ∈ dualWeyl ℂ n n (sgNat sg)),
      fockF (P0 F) v = fockF F (rename (colEmb (n + 1) n) (io ⟨_, hy⟩)))
    (g : GL (Fin n) ℂ) (H : GL (Fin (n + 1)) ℂ)
    (hH : (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = blockMat (g : Matrix (Fin n) (Fin n) ℂ))
    (F : MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ) :
    P0 (sqAct ℂ (n + 1) lt H F) = sqAct ℂ n sg g (P0 F) := by
  set c0 := sg.detShift.toNat with hc0
  have tw1 := (twist_facts lt sg h0 hI).1
  have hmem : ∀ v ∈ delSq ℂ n sg, dpow n c0 * v ∈ dualWeyl ℂ n n (sgNat sg) := fun v hv =>
    Formalism.GradedWeylDivisibility.weylLeDual ℂ n n le_rfl _ (fun a b h => by
      rw [sgNat_eq lt sg h0 hI]; exact Nat.add_le_add_right (natW_anti sg h) _) (tw1 v hv)
  have hsq : sqAct ℂ n sg g (P0 F) ∈ delSq ℂ n sg := by
    unfold sqAct
    exact Submodule.smul_mem _ _ (delSq_rowAct sg _ _ (hP0V F))
  refine eq_of_fock _ _ _ (hP0V _) hsq fun v hv => ?_
  set gb : Matrix (Fin n) (Fin n) ℂ := (g : Matrix (Fin n) (Fin n) ℂ).map star with hgb
  have hv' : rowAct ℂ gb v ∈ delSq ℂ n sg := delSq_rowAct sg gb v hv

  rw [hP0 _ v hv (hmem v hv), sqAct_of_last_zero ℂ lt h0 H F, Formalism.GradedWeylDivisibility.fockRowAdj]
  have hHc : (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).transpose.conjTranspose = Formalism.BranchingDeterminantCap.extM ℂ gb := by
    rw [Matrix.conjTranspose, Matrix.transpose_transpose, hH, blockMat_eq_extM, extM_map_star]
  rw [hHc, rowAct_rename]
  have hy' : rowAct ℂ gb (dpow n c0 * v) = (gb.det ^ c0) • (dpow n c0 * rowAct ℂ gb v) := by
    rw [map_mul, rowAct_dpow, smul_eq_C_mul, mul_assoc]
  have hmem' : rowAct ℂ gb (dpow n c0 * v) ∈ dualWeyl ℂ n n (sgNat sg) :=
    Formalism.GradedWeylDivisibility.dualWeylRowStable ℂ n n _ gb _ (hmem v hv)
  rw [← hio2 gb ⟨_, hmem v hv⟩ ⟨_, hmem'⟩ rfl]
  have hsub : (⟨_, hmem'⟩ : ↥(dualWeyl ℂ n n (sgNat sg))) = (gb.det ^ c0) • ⟨_, hmem _ hv'⟩ := by
    apply Subtype.ext
    rw [Submodule.coe_smul]
    exact hy'
  rw [hsub, map_smul, map_smul, fockF_smul_right_eq_star_mul, ← hP0 F _ hv' (hmem _ hv')]

  unfold sqAct
  rw [fockF_smul_left', Formalism.GradedWeylDivisibility.fockRowAdj]
  have hgc : ((g : Matrix (Fin n) (Fin n) ℂ).transpose).conjTranspose = gb := by
    rw [Matrix.conjTranspose, Matrix.transpose_transpose]
  rw [hgc, detPow_eq g _ (detShift_nonneg lt sg h0 hI), ← hc0, hgb, det_map_star, star_pow, star_star]
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality

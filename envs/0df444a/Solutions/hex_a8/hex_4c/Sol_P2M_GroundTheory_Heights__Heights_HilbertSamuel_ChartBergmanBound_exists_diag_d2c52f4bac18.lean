-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartBergmanBound_exists_diag_d2c52f4bac18
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:16:03.123209+00:00
-- url     : https://prove2.me/submissions/da14e798-f8ec-4265-820a-8ab244dcaed5

import Mathlib
import Definitions.hex_29.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergman
import Definitions.hex_4b.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartBergman
import Definitions.hex_9a.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsComplexTaylor
import Definitions.hex_6a.hex_4c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCIsHermitian
import Definitions.hex_05.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartBergmanBound
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology Asymptotics ReciprocityTheory.AnForm Matrix
open scoped ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChartBergmanBound
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ChartBergmanBound
theorem _root_.solution {D : ℕ} {H : Matrix (Fin D) (Fin D) ℂ} (hH : H.PosSemidef) :
    ∃ (N : Matrix (Fin D) (Fin D) ℂ) (lam : Fin D → ℝ), Complex.normSq N.det = 1 ∧
      Function.Injective (fun w : Fin D → ℂ => N *ᵥ w) ∧ (∀ j, 0 ≤ lam j) ∧
      H.det = ∏ j, (lam j : ℂ) ∧
      ∀ w : Fin D → ℂ, ((N *ᵥ w) ⬝ᵥ (H *ᵥ star (N *ᵥ w))).re = ∑ j, lam j * ‖w j‖ ^ 2 := by
  classical
  obtain ⟨V, hVu, e, he0, hdet', hspec⟩ : ∃ V ∈ unitary (Matrix (Fin D) (Fin D) ℂ), ∃ e : Fin D → ℝ,
      (∀ j, 0 ≤ e j) ∧ H.det = ∏ j, (e j : ℂ) ∧
        H = V * Matrix.diagonal (fun j => (e j : ℂ)) * star V :=
    ⟨_, hH.1.eigenvectorUnitary.2, hH.1.eigenvalues, hH.eigenvalues_nonneg,
      by rw [hH.1.det_eq_prod_eigenvalues]; rfl, hH.1.spectral_theorem.trans (by rw [Unitary.conjStarAlgAut_apply]; rfl)⟩
  have h1 : star V * V = 1 := Unitary.star_mul_self_of_mem hVu
  refine ⟨(star V)ᵀ, e, ?_, ?_, he0, hdet', ?_⟩
  · have hd : V.det ∈ unitary ℂ := Matrix.det_of_mem_unitary hVu
    have hd1 : star V.det * V.det = 1 := Unitary.star_mul_self_of_mem hd
    rw [det_transpose, star_eq_conjTranspose, det_conjTranspose, Complex.star_def,
      Complex.normSq_conj]
    have : (Complex.normSq V.det : ℂ) = 1 := by
      rw [← Complex.mul_conj, mul_comm, ← Complex.star_def, hd1]
    exact_mod_cast this
  · intro w w' h
    have key : ∀ u : Fin D → ℂ, Vᵀ *ᵥ ((star V)ᵀ *ᵥ u) = u := fun u => by
      rw [mulVec_mulVec, ← transpose_mul, h1, transpose_one, one_mulVec]
    have h' := congrArg (fun u => Vᵀ *ᵥ u) h
    simpa only [key] using h'
  · intro w
    subst hspec
    have hz : ((star V)ᵀ *ᵥ w) ᵥ* V = w := by
      rw [mulVec_transpose, vecMul_vecMul, h1, vecMul_one]
    have hs : star V *ᵥ star ((star V)ᵀ *ᵥ w) = star w := by
      conv_rhs => rw [← hz, star_vecMul]
      rfl
    have hq : ((star V)ᵀ *ᵥ w) ⬝ᵥ ((V * Matrix.diagonal (fun j => (e j : ℂ)) * star V) *ᵥ
        star ((star V)ᵀ *ᵥ w)) = w ⬝ᵥ (Matrix.diagonal (fun j => (e j : ℂ)) *ᵥ star w) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, hs, dotProduct_mulVec, hz]
    rw [hq]
    simp only [dotProduct, mulVec_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_mul, Complex.ofReal_re]
end GroundTheory.Heights₂.Heights.HilbertSamuel.ChartBergmanBound

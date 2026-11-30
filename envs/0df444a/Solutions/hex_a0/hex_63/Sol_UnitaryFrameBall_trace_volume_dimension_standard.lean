-- Prove2me | solution 1 for UnitaryFrameBall.trace_volume_dimension_standard
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:56:19.318621+00:00
-- url     : https://prove2.me/submissions/e4f8707d-f11a-49a5-a478-8fbde29a7775

import Definitions.hex_6c.hex_80.Def_Development_WeilBound_CoreStatements_ArcCellEmbeddings_Imports
import Definitions.hex_2f.hex_72.Def_Development_WeilBound_CoreStatements_ArcCellEmbeddings_TraceVolumeDimensionStandard
import Theorems.hex_50.hex_34.Thm_UnitaryFrameBall_Iso_TT_apply
import Theorems.hex_16.hex_4b.Thm_UnitaryFrameBall_Iso_theta_theta
import Theorems.hex_a8.hex_07.Thm_UnitaryFrameBall_Iso_trForm_TT
import Theorems.hex_56.hex_70.Thm_UnitaryFrameBall_Tr_gram_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Matrix Metric Set GlobalTheory.SUVol GlobalTheory.CompanionTheory.Ar.abelian₂
open scoped ENNReal NNReal Pointwise
noncomputable section
open UnitaryFrameBall.Iso UnitaryFrameBall.Tr
namespace UnitaryFrameBall
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] (r : ℕ) (H : ι → Matrix (Fin r) (Fin r) ℂ), (∀ i, IsSignMat (H i)) → ∀ (n : ℕ) (b : Module.Basis (Fin n) ℝ (suLie H)), n ≤ 2 * r ^ 2 * Fintype.card ι ∧ ∃ b₀ : Module.Basis (Fin n) ℝ (suLie (fun _ : ι => (1 : Matrix (Fin r) (Fin r) ℂ))), ∀ ρ : ℝ, trVol b (lieBall H ρ) = trVol b₀ (lieBall (fun _ : ι => (1 : Matrix (Fin r) (Fin r) ℂ)) ρ) := by
  intro ι _ r H hH n b
  constructor
  · have h1 := Module.finrank_eq_card_basis b
    have h2 := Submodule.finrank_le (suLie H)
    rw [h1, Fintype.card_fin, Module.finrank_pi_fintype, Module.finrank_matrix, Complex.finrank_real_complex,
      Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
    exact h2.trans_eq (by ring)
  choose e he hHe using hH
  obtain rfl : H = fun i => Matrix.diagonal (e i) := funext hHe
  refine ⟨b.map (TT he), fun ρ => ?_⟩
  unfold trVol
  congr 1
  · have h1 : (Matrix.of fun k l => trForm ((b.map (TT he)) k).1 ((b.map (TT he)) l).1) =
        LinearMap.BilinForm.toMatrix b ((trB _).compRight (theta he)) := by
      ext k l
      rw [LinearMap.BilinForm.toMatrix_apply, Matrix.of_apply, Module.Basis.map_apply, Module.Basis.map_apply,
        trForm_TT]
      rfl
    have h2 : |LinearMap.det (theta he)| = 1 := by
      have := congrArg LinearMap.det (theta_theta he)
      rw [LinearMap.det_comp, LinearMap.det_id] at this
      rcases mul_self_eq_one_iff.1 this with h | h <;> simp [h]
    rw [h1, gram_eq, LinearMap.BilinForm.toMatrix_compRight, Matrix.det_mul, LinearMap.det_toMatrix, abs_mul, h2,
      mul_one]
  · congr 1
    have hn : ∀ X i a c, ‖(TT he X).1 i a c‖ = ‖X.1 i a c‖ := fun X i a c => by
      rw [TT_apply, norm_mul, norm_ww, one_mul]
    have hm : ∀ X, (b.map (TT he)).equivFun (TT he X) = b.equivFun X := fun X => by
      ext k; simp
    ext t
    constructor
    · rintro ⟨X, hX, rfl⟩
      exact ⟨TT he X, fun i a c => (hn X i a c).trans_le (hX i a c), hm X⟩
    · rintro ⟨Y, hY, rfl⟩
      obtain ⟨X, rfl⟩ := (TT he).surjective Y
      exact ⟨X, fun i a c => (hn X i a c).symm.trans_le (hY i a c), (hm X).symm⟩
end UnitaryFrameBall

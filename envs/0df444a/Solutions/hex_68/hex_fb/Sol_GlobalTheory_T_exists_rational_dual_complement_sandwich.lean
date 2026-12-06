-- Prove2me | solution 1 for GlobalTheory.T.exists_rational_dual_complement_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:55:14.367773+00:00
-- url     : https://prove2.me/submissions/882b3c12-c96c-4fcd-a789-3c7dbd09e1d1

import Mathlib
import Definitions.hex_04.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalDualComplementSandwich
import Definitions.hex_15.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanXMulStarRat
import Definitions.hex_88.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalDualComplementSandwichStatement
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_c8.hex_44.Thm_Formalism_L2_Theta_gram_det_ne
import Theorems.hex_d1.hex_4f.Thm_GlobalTheory_DualPairCheck_cA_incA
import Theorems.hex_e0.hex_d7.Thm_GlobalTheory_DualPairCompare_embedding_xi_zero_ne_zero
import Theorems.hex_6c.hex_ba.Thm_GlobalTheory_MixModel_symplO_eq
import Theorems.hex_a8.hex_16.Thm_GlobalTheory_PerfectCompl_emb_rat
import Theorems.hex_2f.hex_1d.Thm_GlobalTheory_PerfectCompl_exists_left_inv
import Theorems.hex_e8.hex_04.Thm_GlobalTheory_PerfectCompl_hO_emb_right
import Theorems.hex_49.hex_7b.Thm_GlobalTheory_PerfectCompl_pr_emb
import Theorems.hex_c4.hex_9e.Thm_GlobalTheory_PerfectCompl_pr_rat
import Theorems.hex_e3.hex_d8.Thm_GlobalTheory_PerfectCompl_pr_sub
import Theorems.hex_6d.hex_67.Thm_GlobalTheory_PerfectCompl_sum_single_left
import Theorems.hex_be.hex_73.Thm_GlobalTheory_PerfectCompl_sum_single_right
import Theorems.hex_a6.hex_9c.Thm_GlobalTheory_PerfectCompl_symplO_emb
import Theorems.hex_bc.hex_99.Thm_GlobalTheory_PerfectCompl_symplO_emb_any
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_PerfectCompl_trace_nondeg
import Theorems.hex_98.hex_a0.Thm_GlobalTheory_RatAnnih_ratL_annihilator
import Theorems.hex_6f.hex_bb.Thm_GlobalTheory_SymplecticOrthogonalSesquilinear_symplO_rat
import Theorems.hex_a5.hex_b4.Thm_GlobalTheory_SymplecticOrthogonalSesquilinear_trace_one_tmul
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.MixModel
variable {D : D7}
local infixl:70 " ⬝ " => HMul.hMul
section Gram
variable (S : HSp D)
end Gram
end GlobalTheory.MixModel
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem GlobalTheory.PerfectCompl.exists_dual_complement : ∀ (D : D7) (V W : HSp D) (a b : ℕ) (P : Matrix (Fin W.rank) (Fin a) D.host.E) (Q : Matrix (Fin b) (Fin V.rank) D.host.E), P.rank = a → Q.rank = b → ∀ (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∃ (P' : Matrix (Fin W.rank) (Fin a) D.host.E) (Q' : Matrix (Fin b) (Fin V.rank) D.host.E), (∀ x : WO V W, ∃ s : Mx D a b, ∀ y : Mx D a b, symplO V W (x - GlobalTheory.IsoMean.emb V W P' Q' s) (GlobalTheory.IsoMean.emb V W P Q y) = 0) ∧ (∀ s : Mx D a b, (∀ y : Mx D a b, symplO V W (GlobalTheory.IsoMean.emb V W P' Q' s) (GlobalTheory.IsoMean.emb V W P Q y) = 0) → s = 0) ∧ (∀ s : Mx D a b, (∀ γ ∈ GlobalTheory.MixModel.ratMx D a b, ψ (symplO V W (GlobalTheory.IsoMean.emb V W P' Q' s) (GlobalTheory.IsoMean.emb V W P Q γ)) = 1) ↔ s ∈ GlobalTheory.MixModel.ratMx D a b) ∧ (∀ γ ∈ GlobalTheory.MixModel.ratMx D a b, (∀ s : Mx D a b, ψ (symplO V W (GlobalTheory.IsoMean.emb V W P' Q' s) (GlobalTheory.IsoMean.emb V W P Q γ)) = 1) → γ = 0) := by
  intro D V W a b P Q hP hQ ψ hψ
  haveI : Module.Finite D.host.F D.host.E := Module.finite_of_finrank_pos (by rw [D.sp.cm.deg2]; norm_num)
  obtain ⟨L, hL⟩ := GlobalTheory.PerfectCompl.exists_left_inv P hP
  obtain ⟨L', hL'⟩ := GlobalTheory.PerfectCompl.exists_left_inv Qᵀ (by rw [Matrix.rank_transpose]; exact hQ)
  have hR : Q * L'ᵀ = 1 := by
    have := congrArg Matrix.transpose hL'
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at this
  have hA : Pᴴ * W.gram * (W.gram⁻¹ * Lᴴ) = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ (GlobalTheory.MixModel.gram_isUnit_det W), ← conjTranspose_mul, hL,
      conjTranspose_one]
  have hB : (L'ᵀ)ᴴ * V.gram * V.gram⁻¹ * Qᴴ = 1 := by
    rw [Matrix.mul_nonsing_inv_cancel_right _ _ (GlobalTheory.MixModel.gram_isUnit_det V), ← conjTranspose_mul, hR, conjTranspose_one]
  clear hL hL' hR
  obtain ⟨P', Q', hA, hB⟩ : ∃ (P' : Matrix (Fin W.rank) (Fin a) D.host.E) (Q' : Matrix (Fin b) (Fin V.rank) D.host.E),
      Pᴴ * W.gram * P' = 1 ∧ Q' * V.gram⁻¹ * Qᴴ = 1 := ⟨_, _, hA, hB⟩
  refine ⟨P', Q', ?_, ?_, ?_, ?_⟩
  · intro x
    refine ⟨GlobalTheory.PerfectCompl.pr V W P Q x, fun y => ?_⟩
    rw [GlobalTheory.MixModel.symplO_eq, GlobalTheory.PerfectCompl.hO_emb_right, GlobalTheory.PerfectCompl.pr_sub, GlobalTheory.PerfectCompl.pr_emb V W hA hB, sub_self,
      Matrix.mul_zero, Matrix.trace_zero, mul_zero, map_zero]
  · intro s hs
    ext i j
    rw [Matrix.zero_apply]
    apply GlobalTheory.PerfectCompl.trace_nondeg
    intro w
    have h := hs (Matrix.single i j (cA D (incA D D.host.xi0⁻¹ * w)))
    rw [GlobalTheory.PerfectCompl.symplO_emb V W hA hB, GlobalTheory.PerfectCompl.sum_single_left, cA_cA] at h
    rw [← h]
    congr 1
    rw [← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (GlobalTheory.DualPairCompare.embedding_xi_zero_ne_zero D), map_one, one_mul]
  · intro s
    constructor
    · intro h
      have hx : GlobalTheory.IsoMean.emb V W P' Q' s ∈ ratL W V := by
        refine (GlobalTheory.RatAnnih.ratL_annihilator D ψ hψ V W _).1 fun z hz => ?_
        rw [GlobalTheory.PerfectCompl.symplO_emb_any V W hA hB]
        exact h _ (GlobalTheory.PerfectCompl.pr_rat V W _ _ hz)
      have := GlobalTheory.PerfectCompl.pr_rat V W P Q hx
      rwa [GlobalTheory.PerfectCompl.pr_emb V W hA hB] at this
    · rintro ⟨s0, rfl⟩ γ ⟨γ0, rfl⟩
      rw [GlobalTheory.PerfectCompl.emb_rat, GlobalTheory.PerfectCompl.emb_rat]
      obtain ⟨c, hc⟩ := GlobalTheory.SymplecticOrthogonalSesquilinear.symplO_rat D V W (P' * s0 * Q') (P * γ0 * Q)
      rw [hc]
      exact hψ.1.2.2.1 c
  · rintro γ ⟨g, rfl⟩ h
    by_contra hne
    have hex : ∃ i j, g i j ≠ 0 := by
      by_contra hall
      push_neg at hall
      apply hne
      ext i j
      show incA D (g i j) = 0
      rw [hall i j, map_zero]
    obtain ⟨i, j, hij⟩ := hex
    obtain ⟨x0, hx0⟩ := hψ.1.2.2.2
    apply hx0
    have hc : star (g i j) ≠ 0 := star_ne_zero.2 hij
    have h1 := h (Matrix.single i j
      (x0 • incA D (D.host.xi0⁻¹ * (star (g i j))⁻¹ * algebraMap D.host.F D.host.E (1 / 2))))
    rw [GlobalTheory.PerfectCompl.symplO_emb V W hA hB, GlobalTheory.PerfectCompl.sum_single_right] at h1
    have e0 : ((incA D).toAddMonoidHom.mapMatrix (m := Fin a) (n := Fin b) g) i j = incA D (g i j) := rfl
    rw [e0] at h1
    have e3 : incA D D.host.xi0 * (cA D (incA D (g i j)) *
        x0 • incA D (D.host.xi0⁻¹ * (star (g i j))⁻¹ * algebraMap D.host.F D.host.E (1 / 2))) =
        x0 • incA D (algebraMap D.host.F D.host.E (1 / 2)) := by
      rw [GlobalTheory.DualPairCheck.cA_incA, mul_smul_comm, mul_smul_comm, ← map_mul, ← map_mul]
      congr 2
      field_simp [GlobalTheory.DualPairCompare.embedding_xi_zero_ne_zero D, hc]
    have t : Algebra.trace (AF D.host.F) (AE D) (incA D (algebraMap D.host.F D.host.E (1 / 2))) = 1 := by
      have := GlobalTheory.SymplecticOrthogonalSesquilinear.trace_one_tmul (F := D.host.F) (E := D.host.E) (AF D.host.F)
        (algebraMap D.host.F D.host.E (1 / 2))
      rw [Algebra.trace_algebraMap, D.sp.cm.deg2] at this
      refine this.trans ?_
      norm_num
    rw [e3, map_smul, t, smul_eq_mul, mul_one] at h1
    exact h1
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (V W : HSp D) (a b : ℕ) (P : Matrix (Fin W.rank) (Fin a) D.host.E) (Q : Matrix (Fin b) (Fin V.rank) D.host.E), P.rank = a → Q.rank = b → ∀ (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∃ (P' : Matrix (Fin W.rank) (Fin a) D.host.E) (Q' : Matrix (Fin b) (Fin V.rank) D.host.E), (∀ x : WO V W, ∃ s : Mx D a b, ∀ y : Mx D a b, symplO V W (x - GlobalTheory.IsoMean.emb V W P' Q' s) (GlobalTheory.IsoMean.emb V W P Q y) = 0) ∧ (∀ s : Mx D a b, (∀ y : Mx D a b, symplO V W (GlobalTheory.IsoMean.emb V W P' Q' s) (GlobalTheory.IsoMean.emb V W P Q y) = 0) → s = 0) ∧ (∀ s : Mx D a b, (∀ γ ∈ GlobalTheory.MixModel.ratMx D a b, ψ (symplO V W (GlobalTheory.IsoMean.emb V W P' Q' s) (GlobalTheory.IsoMean.emb V W P Q γ)) = 1) ↔ s ∈ GlobalTheory.MixModel.ratMx D a b) ∧ (∀ γ ∈ GlobalTheory.MixModel.ratMx D a b, (∀ s : Mx D a b, ψ (symplO V W (GlobalTheory.IsoMean.emb V W P' Q' s) (GlobalTheory.IsoMean.emb V W P Q γ)) = 1) → γ = 0) := by
  first | exact @GlobalTheory.PerfectCompl.exists_dual_complement | exact GlobalTheory.PerfectCompl.exists_dual_complement | (intros; apply GlobalTheory.PerfectCompl.exists_dual_complement <;> assumption)

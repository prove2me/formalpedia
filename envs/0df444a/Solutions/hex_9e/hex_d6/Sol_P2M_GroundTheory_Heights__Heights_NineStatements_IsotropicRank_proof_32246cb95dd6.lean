-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_IsotropicRank_proof_32246cb95dd6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:44:44.73494+00:00
-- url     : https://prove2.me/submissions/259eb380-409e-44d2-a7ac-2f815bd622df

import Mathlib
import Definitions.hex_34.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StIsotropicRank
import Definitions.hex_3b.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ShortIsotropic
import Definitions.hex_8f.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PIsotropicRank
import Theorems.hex_4d.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_IsotropicRank_hermForm_span_eq_zero_fb322dc27ed9
import Theorems.hex_44.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_IsotropicRank_nonempty_cmType_7515b62b778b
import Theorems.hex_29.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_IsotropicRank_mulVec_map_injective_c27b030a24fa
import Theorems.hex_26.hex_79.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_emb_hermForm_0e145000e433
import Theorems.hex_79.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_form_witt_a35c832b340d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open NumberField
open scoped Matrix
open GroundTheory.Heights₂.Heights.NineStatements.IsotropicRank
namespace GroundTheory.Heights₂.Heights.NineStatements.IsotropicRank
theorem _root_.solution : IsotropicRank.Statement := by
  intro Em _ _ _ Ψ _ N j A S hS
  obtain ⟨τ⟩ := nonempty_cmType A
  obtain ⟨P, hPu, hP⟩ := A.signature τ
  set U := Submodule.span Em S
  set r := Module.finrank Em U
  let b := Module.finBasis Em U
  let M : Matrix (Fin N) (Fin r) Em := Matrix.of fun i a => (b a : Fin N → Em) i
  have hMv : ∀ c, M *ᵥ c = ∑ a, c a • (b a : Fin N → Em) := by
    intro c
    ext i
    simp [M, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hli : LinearIndependent Em fun a => (b a : Fin N → Em) :=
    b.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
  have hM : Function.Injective M.mulVec := by
    intro c d hcd
    have h0 : ∑ a, (c - d) a • (b a : Fin N → Em) = 0 := by
      rw [← hMv, Matrix.mulVec_sub]
      exact sub_eq_zero.mpr hcd
    funext a
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ h0 a)
  have hz : ∀ a a', hermForm Em A.H (b a) (b a') = 0 := fun a a' =>
    hermForm_span_eq_zero A.H S hS _ (b a).2 _ (b a').2
  set Mτ := M.map (A.emb τ)
  set Hτ := A.H.map (A.emb τ)
  have hG : Mτᴴ * Hτ * Mτ = 0 := by
    ext a a'
    have h := ShortIsotropic.emb_hermForm (A.emb τ) A.H (b a) (b a')
    rw [hz a a', map_zero] at h
    rw [Matrix.zero_apply, h]
    simp only [Mτ, Hτ, M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.of_apply,
      dotProduct, Matrix.mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hq : ∀ c, star (Mτ *ᵥ c) ⬝ᵥ (Hτ *ᵥ (Mτ *ᵥ c)) = 0 := by
    intro c
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      hG, Matrix.zero_mulVec, dotProduct_zero]
  let g : Fin (N - j) → Fin N := fun k => ⟨j + k, by omega⟩
  let f : (Fin r → ℂ) →ₗ[ℂ] (Fin (N - j) → ℂ) := LinearMap.funLeft ℂ ℂ g ∘ₗ Matrix.mulVecLin (P⁻¹ * Mτ)
  have hinj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr fun c hc => ?_
    set y := P⁻¹ *ᵥ (Mτ *ᵥ c)
    have hy0 : ∀ a : Fin N, j ≤ (a : ℕ) → y a = 0 := by
      intro a ha
      have h := congrFun hc ⟨a - j, by omega⟩
      simp only [f, LinearMap.coe_comp, Function.comp_apply, LinearMap.funLeft_apply, Matrix.mulVecLin_apply,
        ← Matrix.mulVec_mulVec, Pi.zero_apply] at h
      have hg : g ⟨a - j, by omega⟩ = a := Fin.ext (by simp only [g]; omega)
      rwa [hg] at h
    have hw := ShortIsotropic.form_witt hP (Mτ *ᵥ c) (Mτ *ᵥ c)
    rw [hq c] at hw
    have hsum : ∑ a, Complex.normSq (y a) = 0 := by
      have h := congrArg Complex.re hw.symm
      simp only [signMat, Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, Complex.re_sum,
        Complex.zero_re] at h
      rw [← h]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : (a : ℕ) < j
      · simp only [ha, if_true, one_mul, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
          Complex.normSq_apply]
        ring
      · have h0 : ((P⁻¹ * Mτ) *ᵥ c) a = 0 := by
          rw [← Matrix.mulVec_mulVec]
          exact hy0 a (by omega)
        have h1 : y a = 0 := hy0 a (by omega)
        simp [ha, h0, h1]
    have hy : y = 0 := by
      funext a
      have h := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => Complex.normSq_nonneg (y a)).mp hsum a
        (Finset.mem_univ a)
      exact Complex.normSq_eq_zero.mp h
    have hMc : Mτ *ᵥ c = 0 := by
      have : Mτ *ᵥ c = P *ᵥ y := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hPu, Matrix.one_mulVec]
      rw [this, hy, Matrix.mulVec_zero]
    exact mulVec_map_injective (A.emb τ) M hM (hMc.trans (Matrix.mulVec_zero Mτ).symm)
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simpa only [Module.finrank_fin_fun] using this
end GroundTheory.Heights₂.Heights.NineStatements.IsotropicRank

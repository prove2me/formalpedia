-- Prove2me | solution 1 for FiniteEnergyPlane.graphDbarJet_rescaled_bounds_near_puncture
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-18T09:40:40.094881+00:00
-- url     : https://prove2.me/submissions/c060bf4d-7c3e-4bab-b9b9-29782be6cc23
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Theorems.hex_dc.hex_a5.Thm_FiniteEnergyPlane_jtilde_smul_of_pos
import Theorems.hex_c4.hex_55.Thm_FiniteEnergyPlane_graphDbarJet_weight_rescale
import Theorems.hex_41.hex_ae.Thm_FiniteEnergyPlane_graphDbarJet_bounds_of_chart_bounds
import Theorems.hex_c3.hex_d2.Thm_FiniteEnergyPlane_graphChart_rescaled_bounds_near_puncture
import Theorems.hex_d9.hex_fe.Thm_FiniteEnergyPlane_contDiffOn_jtilde_param



/-!
# END 7a62bf57: glue
-/

namespace FiniteEnergyPlane

open Metric Set
open scoped ContDiff

noncomputable section

namespace ENDR

/-- The linear map `(g, h) ↦ (g, h + curry⁻¹ (d ⊗ g))`. -/
def corrL (d : ℂ →L[ℝ] ℝ) : (ℂ →L[ℝ] (ℂ [×1]→L[ℝ] ℂ)) :=
  ((continuousMultilinearCurryFin1 ℝ ℂ ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (ContinuousLinearMap.smulRightL ℝ ℂ ℂ d)

lemma norm_corrL_le (d : ℂ →L[ℝ] ℝ) : ‖corrL d‖ ≤ ‖d‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
  simp only [corrL, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.norm_map]
  change ‖d.smulRight u‖ ≤ ‖d‖ * ‖u‖
  rw [ContinuousLinearMap.norm_smulRight_apply]

/-- `(g, h) ↦ (g, h + T g)` as a continuous linear equivalence. -/
def shearE (T : ℂ →L[ℝ] (ℂ [×1]→L[ℝ] ℂ)) :
    (ℂ × (ℂ [×1]→L[ℝ] ℂ)) ≃L[ℝ] (ℂ × (ℂ [×1]→L[ℝ] ℂ)) :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.id ℝ _ + (ContinuousLinearMap.inr ℝ ℂ _).comp
      (T.comp (ContinuousLinearMap.fst ℝ ℂ _)))
    (ContinuousLinearMap.id ℝ _ - (ContinuousLinearMap.inr ℝ ℂ _).comp
      (T.comp (ContinuousLinearMap.fst ℝ ℂ _)))
    (fun u => by ext <;> simp)
    (fun u => by ext <;> simp)

lemma shearE_apply (T : ℂ →L[ℝ] (ℂ [×1]→L[ℝ] ℂ)) (u : ℂ × (ℂ [×1]→L[ℝ] ℂ)) :
    shearE T u = (u.1, u.2 + T u.1) := by
  ext <;> simp [shearE]

lemma norm_shearE_le (T : ℂ →L[ℝ] (ℂ [×1]→L[ℝ] ℂ)) :
    ‖(shearE T : (ℂ × (ℂ [×1]→L[ℝ] ℂ)) →L[ℝ] (ℂ × (ℂ [×1]→L[ℝ] ℂ)))‖ ≤ 1 + ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  rw [ContinuousLinearEquiv.coe_coe, shearE_apply]
  have h1 : ‖u.1‖ ≤ ‖u‖ := norm_fst_le u
  have h2 : ‖u.2‖ ≤ ‖u‖ := norm_snd_le u
  have h3 : ‖T u.1‖ ≤ ‖T‖ * ‖u‖ :=
    (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
  rw [Prod.norm_def]
  refine max_le (h1.trans (by nlinarith [norm_nonneg T, norm_nonneg u])) ?_
  calc ‖u.2 + T u.1‖ ≤ ‖u.2‖ + ‖T u.1‖ := norm_add_le _ _
    _ ≤ (1 + ‖T‖) * ‖u‖ := by nlinarith

theorem graphDbarJet_rescaled_bounds_near_puncture_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1)
    (hΓ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (c : ℝ) (Φ : ℂ × ℂ → V 1)
    (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (J : Λ → V 1 → V 1 →L[ℝ] V 1) (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (w₀ : ℂ) (hw₀ : w₀ ∈ Γ₀) :
    ∃ ε > 0, ∃ δ > 0, ∃ M : ℝ, ∀ z : ℂ, 0 < ‖z - w₀‖ → ‖z - w₀‖ < ε →
      ∀ x ∈ ball ((p₀, 0, 0) : Λ × (ℂ × (ℂ [×1]→L[ℝ] ℂ)) × (ℂ [×2]→L[ℝ] ℂ)) δ, ∀ m ≤ 3,
        ‖iteratedFDeriv ℝ m (fun w : Λ × (ℂ × (ℂ [×1]→L[ℝ] ℂ)) × (ℂ [×2]→L[ℝ] ℂ) =>
          graphDbarJet Φ (Jtilde H (J w.1)) Γ₀ z w.2.1.1 ((cylWeight Γ₀ z)⁻¹ • w.2.1.2)
            (((cylWeight Γ₀ z)⁻¹) ^ 2 • w.2.2)) x‖ ≤ M := by
  obtain ⟨ε, hε, r, hr, hB⟩ :=
    graphChart_rescaled_bounds_near_puncture H hH e ρ Γ₀ u₀ hΓ c Φ hΦ w₀ hw₀
  obtain ⟨C, hC⟩ := hB 5
  have hJt := contDiffOn_jtilde_param H hH J hsmooth
  obtain ⟨δ, hδ, M, hU⟩ := graphDbarJet_bounds_of_chart_bounds
    (fun p => Jtilde H (J p)) hJt p₀ r C hr
  refine ⟨ε, hε, δ, hδ, (1 + C) * M, fun z hz0 hzε x hx m hm => ?_⟩
  obtain ⟨hzΓ, hdw, hz⟩ := hC z hz0 hzε
  set Φz : ℂ × ℂ → V 1 := fun q : ℂ × ℂ =>
    ‖Φ (z, 0)‖⁻¹ • Φ (z + (cylWeight Γ₀ z : ℂ) * q.1, q.2) with hΦz
  have hz' : ∀ b ∈ ball (0 : ℂ) r, ContDiffAt ℝ ∞ Φz (0, b) ∧
      (∀ k ≤ 5, ‖iteratedFDeriv ℝ k Φz (0, b)‖ ≤ C) ∧ C⁻¹ ≤ ‖Φz (0, b)‖ ∧
      ∀ v : ℂ × ℂ, ‖v‖ ≤ C * ‖fderiv ℝ Φz (0, b) v‖ := by
    intro b hb
    obtain ⟨h1, h2, h3, h4⟩ := hz b hb
    refine ⟨h1, h2, ?_, h4⟩
    simpa [hΦz] using h3
  have hbound := hU Φz hz' x hx m hm
  -- the norm `‖Φ (z, 0)‖` is positive
  have hc0 : ‖Φ (z, 0)‖⁻¹ ≠ 0 := by
    have h4 := (hz 0 (mem_ball_self hr)).2.2.2 (1, 0)
    intro h0
    rw [hΦz] at h4
    simp only [h0, zero_smul] at h4
    simp at h4
    linarith
  have hcpos : 0 < ‖Φ (z, 0)‖⁻¹ := lt_of_le_of_ne (inv_nonneg.2 (norm_nonneg _)) (Ne.symm hc0)
  set T := corrL (fderiv ℝ (cylWeight Γ₀) z)
  have hfun : (fun w : Λ × (ℂ × (ℂ [×1]→L[ℝ] ℂ)) × (ℂ [×2]→L[ℝ] ℂ) =>
      graphDbarJet Φ (Jtilde H (J w.1)) Γ₀ z w.2.1.1 ((cylWeight Γ₀ z)⁻¹ • w.2.1.2)
        (((cylWeight Γ₀ z)⁻¹) ^ 2 • w.2.2)) =
      (shearE T) ∘ (fun w : Λ × (ℂ × (ℂ [×1]→L[ℝ] ℂ)) × (ℂ [×2]→L[ℝ] ℂ) =>
        graphDbarJet Φz (Jtilde H (J w.1)) ∅ 0 w.2.1.1 w.2.1.2 w.2.2) := by
    funext w
    rw [Function.comp_apply, shearE_apply,
      graphDbarJet_weight_rescale Φ (Jtilde H (J w.1)) _ hc0
        (fun y => jtilde_smul_of_pos H hH (J w.1) y hcpos) Γ₀ z hzΓ]
    rfl
  rw [hfun, ContinuousLinearEquiv.iteratedFDeriv_comp_left]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  have hT : ‖T‖ ≤ C := (norm_corrL_le _).trans hdw
  have hM0 : 0 ≤ M := le_trans (by positivity) hbound
  have hS := norm_shearE_le T
  beta_reduce at hbound
  exact mul_le_mul (by linarith) hbound (norm_nonneg _) (by linarith [norm_nonneg T])

end ENDR

end

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Set
open scoped ContDiff

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1)
    (hΓ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (c : ℝ) (Φ : ℂ × ℂ → V 1)
    (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (J : Λ → V 1 → V 1 →L[ℝ] V 1) (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (w₀ : ℂ) (hw₀ : w₀ ∈ Γ₀) :
    ∃ ε > 0, ∃ δ > 0, ∃ M : ℝ, ∀ z : ℂ, 0 < ‖z - w₀‖ → ‖z - w₀‖ < ε →
      ∀ x ∈ ball ((p₀, 0, 0) : Λ × (ℂ × (ℂ [×1]→L[ℝ] ℂ)) × (ℂ [×2]→L[ℝ] ℂ)) δ, ∀ m ≤ 3,
        ‖iteratedFDeriv ℝ m (fun w : Λ × (ℂ × (ℂ [×1]→L[ℝ] ℂ)) × (ℂ [×2]→L[ℝ] ℂ) =>
          graphDbarJet Φ (Jtilde H (J w.1)) Γ₀ z w.2.1.1 ((cylWeight Γ₀ z)⁻¹ • w.2.1.2)
            (((cylWeight Γ₀ z)⁻¹) ^ 2 • w.2.2)) x‖ ≤ M :=
  ENDR.graphDbarJet_rescaled_bounds_near_puncture_aux H hH e ρ Γ₀ u₀ hΓ c Φ hΦ J hsmooth p₀ w₀ hw₀

-- Prove2me | solution 1 for GlobalTheory.T.exists_holomorphicFrames_same_periodCoordinates
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:34:43.136985+00:00
-- url     : https://prove2.me/submissions/1f1a1613-caf4-420d-98bf-49b171c27d2d

import Mathlib
import Definitions.hex_7b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicFramesSamePeriodCoordinates
import Definitions.hex_cb.hex_60.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsGenericComponentPointsOffMeagre
import Definitions.hex_91.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicFramesSamePeriodCoordinatesStatement
import Theorems.hex_5d.hex_cf.Thm_GlobalTheory_HolFrameLift_det_mixCol_ne_zero
import Theorems.hex_88.hex_cd.Thm_GlobalTheory_HolFrameLift_det_mixRow_ne_zero
import Theorems.hex_b1.hex_c7.Thm_GlobalTheory_HolFrameLift_differentiableOn_mix
import Theorems.hex_67.hex_8d.Thm_GlobalTheory_HolFrameLift_differentiableOn_of_span
import Theorems.hex_6d.hex_39.Thm_GlobalTheory_HolFrameLift_mem_dom_of_eq
import Theorems.hex_04.hex_30.Thm_GlobalTheory_HolFrameLift_mix_col_eq
import Theorems.hex_27.hex_ce.Thm_GlobalTheory_HolFrameLift_mix_inv_row_eq
import Theorems.hex_c2.hex_be.Thm_GlobalTheory_PeriodLift_hermC_emb_inv_col
import Theorems.hex_7a.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_mem_dom_iff
import Theorems.hex_65.hex_fe.Thm_ReciprocityTheory_ChartRestriction_G_FD_hermC_add_right
import Theorems.hex_29.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_FD_hermC_smul_right
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul lact mat col dmin Wt)
open scoped Matrix ComplexConjugate ComplexOrder
noncomputable section
namespace GlobalTheory.HolFrameLift
open ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
theorem exists_holomorphic_frames : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (B : Set ℂ) (x₁ : ℂ → Frame X.Ψ r), (∀ w ∈ B, x₁ w ∈ X.dom) → (∀ v ∈ X.Λ, ∀ τ a, DifferentiableOn ℂ (fun w => GlobalTheory.GenericFrames.pc X (x₁ w) v τ a) B) → ∃ x : ℂ → Frame X.Ψ r, DifferentiableOn ℂ x B ∧ ∀ w ∈ B, x w ∈ X.dom ∧ ∀ v τ a, GlobalTheory.GenericFrames.pc X (x w) v τ a = GlobalTheory.GenericFrames.pc X (x₁ w) v τ a := by
  intro E _ _ _ r X B x₁ hdom hdiff
  have hemb_add : ∀ (τ : E →+* ℂ) (v v' : Fin r → E),
      Data.emb τ (v + v') = Data.emb τ v + Data.emb τ v' := by
    intro τ v v'
    funext k
    simp [Data.emb]
  have hemb_smul : ∀ (τ : E →+* ℂ) (c : E) (v : Fin r → E),
      Data.emb τ (c • v) = τ c • Data.emb τ v := by
    intro τ c v
    funext k
    simp [Data.emb]
  have hall : ∀ v τ a, DifferentiableOn ℂ (fun w => GlobalTheory.GenericFrames.pc X (x₁ w) v τ a) B := by
    intro v τ a
    by_cases ha : (a : ℕ) < X.p0
    · have key := differentiableOn_of_span (B := B) (X.Λ : Set (Fin r → E)) X.Λ_span
        (fun c => conj (τ.1 c))
        (fun w v => hermC τ.1 X.Gm (col (mat (x₁ w) τ) a) (Data.emb τ.1 v))
        (fun w v v' => by simp only [hemb_add, hermC_add_right])
        (fun w c v => by simp only [hemb_smul, hermC_smul_right])
        (by simp)
        (fun v hv => by simpa [GlobalTheory.GenericFrames.pc, ha] using hdiff v hv τ a) v
      simpa [GlobalTheory.GenericFrames.pc, ha] using key
    · have key := differentiableOn_of_span (B := B) (X.Λ : Set (Fin r → E)) X.Λ_span
        (fun c => τ.1 c)
        (fun w v => ((mat (x₁ w) τ)⁻¹ *ᵥ Data.emb τ.1 v) a)
        (fun w v v' => by simp only [hemb_add, Matrix.mulVec_add, Pi.add_apply])
        (fun w c v => by simp only [hemb_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul])
        (by simp)
        (fun v hv => by simpa [GlobalTheory.GenericFrames.pc, ha] using hdiff v hv τ a) v
      simpa [GlobalTheory.GenericFrames.pc, ha] using key
  have hcolD : ∀ τ : X.Ψ, ∀ a : Fin r, (a : ℕ) < X.p0 → ∀ k,
      DifferentiableOn ℂ (fun w => mat (x₁ w) τ k a) B := by
    intro τ a ha k
    have h := hall (fun b => cc (X.Gm⁻¹ b k)) τ a
    simp only [GlobalTheory.GenericFrames.pc, if_pos ha,
      GlobalTheory.PeriodLift.hermC_emb_inv_col τ.1 X.Gm X.Gm_det] at h
    exact h
  have hrowD : ∀ τ : X.Ψ, ∀ a : Fin r, ¬ (a : ℕ) < X.p0 → ∀ k,
      DifferentiableOn ℂ (fun w => (mat (x₁ w) τ)⁻¹ a k) B := by
    intro τ a ha k
    have he : Data.emb τ.1 (Pi.single k (1 : E)) = Pi.single k 1 := by
      funext j
      by_cases hj : j = k
      · subst hj
        simp [Data.emb]
      · simp [Data.emb, hj]
    have hv : ∀ w, GlobalTheory.GenericFrames.pc X (x₁ w) (Pi.single k 1) τ a = (mat (x₁ w) τ)⁻¹ a k := by
      intro w
      simp only [GlobalTheory.GenericFrames.pc, if_neg ha, he]
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have h := hall (Pi.single k 1) τ a
    simpa only [hv] using h
  choose P hPdet hP using X.signature
  have hdetA : ∀ w ∈ B, ∀ τ, (mat (x₁ w) τ).det ≠ 0 :=
    fun w hw τ => ((Data.mem_dom_iff X _).mp (hdom w hw) τ).1
  have hdetQ : ∀ w ∈ B, ∀ τ,
      (mixCol (fun a : Fin r => (a : ℕ) < X.p0) (mat (x₁ w) τ) (P τ)).det ≠ 0 :=
    fun w hw τ => det_mixCol_ne_zero X (hdom w hw) τ (hP τ)
  refine ⟨fun w τ => mixCol (fun a : Fin r => (a : ℕ) < X.p0) (mat (x₁ w) τ) (P τ) *
      (mixRow (fun a : Fin r => (a : ℕ) < X.p0) (mat (x₁ w) τ) (P τ))⁻¹, ?_, ?_⟩
  · refine differentiableOn_pi.mpr fun τ => differentiableOn_pi.mpr fun i =>
      differentiableOn_pi.mpr fun j => ?_
    exact differentiableOn_mix (fun a : Fin r => (a : ℕ) < X.p0) (P := P τ)
      (A := fun w => mat (x₁ w) τ) (fun w hw => hdetA w hw τ) (fun w hw => hdetQ w hw τ)
      (hcolD τ) (hrowD τ) i j
  · intro w hw
    have hmat : ∀ τ, mat ((fun w τ => mixCol (fun a : Fin r => (a : ℕ) < X.p0) (mat (x₁ w) τ) (P τ) *
        (mixRow (fun a : Fin r => (a : ℕ) < X.p0) (mat (x₁ w) τ) (P τ))⁻¹ : ℂ → Frame X.Ψ r) w) τ =
        mixCol (fun a : Fin r => (a : ℕ) < X.p0) (mat (x₁ w) τ) (P τ) *
        (mixRow (fun a : Fin r => (a : ℕ) < X.p0) (mat (x₁ w) τ) (P τ))⁻¹ := fun τ => rfl
    have hcolEq : ∀ τ, ∀ a : Fin r, (a : ℕ) < X.p0 → ∀ k,
        mat ((fun w τ => mixCol (fun a : Fin r => (a : ℕ) < X.p0) (mat (x₁ w) τ) (P τ) *
        (mixRow (fun a : Fin r => (a : ℕ) < X.p0) (mat (x₁ w) τ) (P τ))⁻¹ : ℂ → Frame X.Ψ r) w) τ k a =
          mat (x₁ w) τ k a := by
      intro τ a ha k
      rw [hmat]
      exact mix_col_eq (fun a : Fin r => (a : ℕ) < X.p0) (hdetA w hw τ) (hdetQ w hw τ) ha k
    have hrowEq : ∀ τ, ∀ a : Fin r, ¬ (a : ℕ) < X.p0 → ∀ k,
        (mat ((fun w τ => mixCol (fun a : Fin r => (a : ℕ) < X.p0) (mat (x₁ w) τ) (P τ) *
        (mixRow (fun a : Fin r => (a : ℕ) < X.p0) (mat (x₁ w) τ) (P τ))⁻¹ : ℂ → Frame X.Ψ r) w) τ)⁻¹ a k =
          (mat (x₁ w) τ)⁻¹ a k := by
      intro τ a ha k
      rw [hmat]
      exact mix_inv_row_eq (fun a : Fin r => (a : ℕ) < X.p0) (hdetA w hw τ) (hdetQ w hw τ) ha k
    have hydet : ∀ τ, (mat ((fun w τ => mixCol (fun a : Fin r => (a : ℕ) < X.p0) (mat (x₁ w) τ) (P τ) *
        (mixRow (fun a : Fin r => (a : ℕ) < X.p0) (mat (x₁ w) τ) (P τ))⁻¹ : ℂ → Frame X.Ψ r) w) τ).det ≠ 0 := by
      intro τ
      rw [hmat, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
      exact mul_ne_zero (hdetQ w hw τ)
        (inv_ne_zero (det_mixRow_ne_zero _ (hdetA w hw τ) (hdetQ w hw τ)))
    refine ⟨mem_dom_of_eq X (hdom w hw) hydet hcolEq hrowEq, ?_⟩
    intro v τ a
    by_cases ha : (a : ℕ) < X.p0
    · have hcol : col (mat ((fun w τ => mixCol (fun a : Fin r => (a : ℕ) < X.p0) (mat (x₁ w) τ) (P τ) *
          (mixRow (fun a : Fin r => (a : ℕ) < X.p0) (mat (x₁ w) τ) (P τ))⁻¹ : ℂ → Frame X.Ψ r) w) τ) a =
          col (mat (x₁ w) τ) a := by
        funext k
        exact hcolEq τ a ha k
      simp only [GlobalTheory.GenericFrames.pc, if_pos ha]
      rw [hcol]
    · simp only [GlobalTheory.GenericFrames.pc, if_neg ha, Matrix.mulVec, dotProduct, hrowEq τ a ha]
end GlobalTheory.HolFrameLift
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
open NumberField
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul lact mat col dmin Wt)
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (B : Set ℂ) (x₁ : ℂ → Frame X.Ψ r), (∀ w ∈ B, x₁ w ∈ X.dom) → (∀ v ∈ X.Λ, ∀ τ a, DifferentiableOn ℂ (fun w => GlobalTheory.GenericFrames.pc X (x₁ w) v τ a) B) → ∃ x : ℂ → Frame X.Ψ r, DifferentiableOn ℂ x B ∧ ∀ w ∈ B, x w ∈ X.dom ∧ ∀ v τ a, GlobalTheory.GenericFrames.pc X (x w) v τ a = GlobalTheory.GenericFrames.pc X (x₁ w) v τ a := by
  first | exact @GlobalTheory.HolFrameLift.exists_holomorphic_frames | exact GlobalTheory.HolFrameLift.exists_holomorphic_frames | (intros; apply GlobalTheory.HolFrameLift.exists_holomorphic_frames <;> assumption)

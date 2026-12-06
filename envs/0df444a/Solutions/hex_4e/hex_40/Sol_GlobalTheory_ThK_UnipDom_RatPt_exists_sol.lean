-- Prove2me | solution 1 for GlobalTheory.ThK.UnipDom.RatPt.exists_sol
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:08:34.584558+00:00
-- url     : https://prove2.me/submissions/472dd38e-a5a0-44d0-bbf4-89b9db6085b8

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnipotentCoordinateSurjective
import Theorems.hex_b8.hex_43.Thm_GlobalTheory_ThK_UnipDom_RatPt_vecMul_eq_zero_of_skew
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipDom GlobalTheory.ThK.UnipDom.RatPt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "fm" => GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.form
theorem solution {σ : E →ₐ[F] E} {B : Base F E} {d d₁ r s i₀ i₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁}
    {H' : Plane E d d₁} (hW : W.IsSkew σ B r s) (hH : H'.IsAdapted σ B W W₁ i₀ i₁) (α : Fin d₁ → E) :
    ∃ t : Fin d → E, (∀ k, (H'.ι *ᵥ Pi.single k 1) ⬝ᵥ (W.J *ᵥ t) = α k) ∧ H'.x ⬝ᵥ (W.J *ᵥ t) = 0 := by
  let vs : Fin d₁ ⊕ Fin 2 → Fin d → E := Sum.elim (fun k => H'.ι *ᵥ Pi.single k 1) ![H'.x, H'.y]
  let A : Matrix (Fin d₁ ⊕ Fin 2) (Fin d) E := Matrix.of fun r => vs r ᵥ* W.J
  have hA : ∀ r t, (A *ᵥ t) r = vs r ⬝ᵥ (W.J *ᵥ t) := by
    intro r t
    simp only [A, Matrix.mulVec, Matrix.of_apply, Matrix.dotProduct_mulVec]
  have hJu : IsUnit W.J := Matrix.vecMul_injective_iff_isUnit.1 (fun a b hab => by
      have := vecMul_eq_zero_of_skew hW (a - b) (by rw [Matrix.sub_vecMul]; exact sub_eq_zero.2 hab)
      exact sub_eq_zero.1 this)
  have hinj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro t ht
    have hr : ∀ r, vs r ⬝ᵥ (W.J *ᵥ t) = 0 := fun r => by
      rw [← hA]; rw [Matrix.mulVecLin_apply] at ht; rw [ht]; rfl
    set q := W.J *ᵥ t with hqdef
    have hι : q ᵥ* H'.ι = 0 := by
      ext k
      have := hr (Sum.inl k)
      simp only [vs, Sum.elim_inl, Matrix.mulVec_single_one] at this
      rw [dotProduct_comm] at this
      exact this
    have hx0 : H'.x ⬝ᵥ q = 0 := hr (Sum.inr 0)
    have hy0 : H'.y ⬝ᵥ q = 0 := hr (Sum.inr 1)
    have hL : ∀ z ∈ W.L, z ⬝ᵥ q = 0 := by
      intro z hz
      obtain ⟨a, b, u, -, -, -, rfl⟩ := hH.split z hz
      rw [add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, hx0, hy0, dotProduct_comm (H'.ι *ᵥ u),
        Matrix.dotProduct_mulVec, hι]
      simp
    have hall : ∀ z, z ⬝ᵥ q = 0 := by
      intro z
      have hz : z ∈ Submodule.span E (W.L : Set (Fin d → E)) := by
        haveI := hW.lat; rw [Submodule.IsLattice.span_eq_top]; trivial
      induction hz using Submodule.span_induction with
      | mem z hz => exact hL z hz
      | zero => simp
      | add a b _ _ ha hb => rw [add_dotProduct, ha, hb, add_zero]
      | smul c a _ ha => rw [smul_dotProduct, ha, smul_zero]
    have hq : q = 0 := funext fun i => by simpa using hall (Pi.single i 1)
    exact (Matrix.mulVec_injective_iff_isUnit.2 hJu) (by rw [← hqdef, hq, Matrix.mulVec_zero])
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hH.rank])).1 hinj
  obtain ⟨t, ht⟩ := hsurj (Sum.elim α 0)
  refine ⟨t, fun k => ?_, ?_⟩
  · have := congrFun ht (Sum.inl k)
    rw [Matrix.mulVecLin_apply, hA] at this
    simpa [vs] using this
  · have := congrFun ht (Sum.inr 0)
    rw [Matrix.mulVecLin_apply, hA] at this
    simpa [vs] using this

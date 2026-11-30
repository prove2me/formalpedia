-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_DualStackedExcExample_graphIdeal_bot_e872d7c0870c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:06:17.339689+00:00
-- url     : https://prove2.me/submissions/6ed09ffb-666e-4c43-8612-a1a396d38708

import Mathlib
import Definitions.hex_fe.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedGraph
import Definitions.hex_59.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedDegree
import Definitions.hex_af.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualLatticeIndex
import Definitions.hex_d2.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExc
import Theorems.hex_3c.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_DualEmbeddingBijective_injective_fef0528528f1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.DualStackedExcExample
open DualTopSimpleSubExample
namespace GroundTheory.Heights₂.Heights.DualStackedExcExample
theorem _root_.solution {T : Type} [Fintype T] [DecidableEq T] [Subsingleton T] (t₀ : T) (a : T → ℤ)
    (ha : a t₀ ≠ 0) :
    graphIdeal (⊥ : Ideal (MRing (dualBlocks T))) (linForm (stackedDiag a)) = ⊥ := by
  set u : MRing (stackedBlocks T) := C (a t₀) * graphFirst t₀ with hu_def
  have hu : u ≠ 0 := mul_ne_zero (fun h => ha (C_eq_zero.mp h)) (X_ne_zero _)
  let θ : MRing (dualBlocks T) ⧸ (⊥ : Ideal (MRing (dualBlocks T))) →+* Localization.Away u :=
    (algebraMap (MRing (stackedBlocks T)) (Localization.Away u)).comp
      (Ideal.Quotient.lift ⊥ (rename fun p : (Σ _ : Unit, T) => (⟨Sum.inl (), p.2⟩ : Σ k, stackedBlocks T k)).toRingHom
        fun f hf => by rw [Submodule.mem_bot] at hf; rw [hf, map_zero])
  let ρ : MvPolynomial Unit (MRing (dualBlocks T) ⧸ (⊥ : Ideal (MRing (dualBlocks T)))) →+*
      Localization.Away u :=
    eval₂Hom θ fun _ => algebraMap _ _ (graphSecond t₀) * IsLocalization.Away.invSelf u
  have hρ : ρ.comp (graphMap ⊥ (linForm (stackedDiag a))) =
      algebraMap (MRing (stackedBlocks T)) (Localization.Away u) := by
    apply MvPolynomial.ringHom_ext
    · intro n
      simp
    · rintro ⟨(u | u), t⟩ <;> obtain ⟨⟩ := u
      · simp [ρ, θ, graphMap]
      · obtain rfl : t₀ = t := Subsingleton.elim (α := T) _ _
        have hg : linForm (ι := dualBlocks T) (ι₂ := dualBlocks T) (stackedDiag a) ⟨(), t₀⟩ =
            C (a t₀) * X ⟨(), t₀⟩ := by
          simp [linForm, stackedDiag, apply_ite C, ite_mul, Finset.sum_ite_eq]
        have h1 : graphMap ⊥ (linForm (stackedDiag a)) (X ⟨Sum.inr (), t₀⟩) =
            C (Ideal.Quotient.mk ⊥ (C (a t₀) * X ⟨(), t₀⟩)) * X () := by
          simp [graphMap, hg]
        have h2 : ρ (C (Ideal.Quotient.mk ⊥ (C (a t₀) * X ⟨(), t₀⟩))) =
            algebraMap (MRing (stackedBlocks T)) (Localization.Away u) u := by
          simp only [ρ, θ, coe_eval₂Hom, eval₂_C, RingHom.comp_apply, Ideal.Quotient.lift_mk,
            AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_mul, rename_C, rename_X]
          rw [← map_mul]
          rfl
        have h3 : ρ (X ()) = algebraMap (MRing (stackedBlocks T)) (Localization.Away u) (graphSecond t₀) *
            IsLocalization.Away.invSelf u := by
          simp [ρ]
        rw [RingHom.comp_apply, h1, map_mul, h2, h3, mul_left_comm, IsLocalization.Away.mul_invSelf, mul_one]
        rfl
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  have h0 : algebraMap (MRing (stackedBlocks T)) (Localization.Away u) f = 0 := by
    rw [← hρ, RingHom.comp_apply, RingHom.mem_ker.mp hf, map_zero]
  exact IsLocalization.injective (Localization.Away u) (powers_le_nonZeroDivisors_of_noZeroDivisors hu)
    (h0.trans (map_zero _).symm)
end GroundTheory.Heights₂.Heights.DualStackedExcExample

-- Prove2me | solution 1 for GlobalTheory.Mem.LiftForms.orth_inf_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:28:12.940963+00:00
-- url     : https://prove2.me/submissions/a471e2bb-dee1-4dbc-8e0e-c719660e7022

import Mathlib
import Definitions.hex_b8.hex_67.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PlaceCharacterEqReferenceIff
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPresExtMemExtBijIsom
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_5e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRangeMulVec
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.DivisionValues
open scoped InnerProductSpace Matrix
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiftForms
variable {K V M : Type} [Field K] {σ : K →+* ℂ} [AddCommGroup V] [Module K V]
  [NormedAddCommGroup M] [InnerProductSpace ℂ M] [FiniteDimensional ℂ M]
namespace GlobalTheory.Mem.LiftForms
theorem _root_.solution (Ker : Submodule ℂ M) (eM : M →ₗ[ℂ] M) (hid : eM ∘ₗ eM = eM) (hsa : eM.IsSymmetric)
    (J : V →ₛₗ[σ] M) (Zl Zg : Set V) (op : V → V) (hop : ∀ x, eM (J x) = J (op x))
    (h1 : ∀ x ∈ Zl, J x ∈ Kerᗮ) (h2 : ∀ w, (∀ x ∈ Zl, inner ℂ (J x) w = 0) → w ∈ Ker)
    (h3 : ∀ x ∈ Zl, op x ∈ Zg) (h4 : Zg ⊆ Zl) (h5 : ∀ x ∈ Zg, op x = x) :
    Kerᗮ ⊓ LinearMap.range eM = Submodule.span ℂ (J '' Zg) ∧
      ∀ y, eM (Kerᗮ.starProjection y) = (Kerᗮ ⊓ LinearMap.range eM).starProjection y := by
  have hN : Kerᗮ = Submodule.span ℂ (J '' Zl) := by
    apply le_antisymm
    · rw [← Submodule.orthogonal_orthogonal (Submodule.span ℂ (J '' Zl))]
      apply Submodule.orthogonal_le
      intro w hw
      exact h2 w fun x hx => hw _ (Submodule.subset_span ⟨x, hx, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      exact h1 x hx
  have hmap : ∀ y ∈ Kerᗮ, eM y ∈ Submodule.span ℂ (J '' Zg) := by
    intro y hy
    rw [hN] at hy
    have : Submodule.span ℂ (J '' Zl) ≤ (Submodule.span ℂ (J '' Zg)).comap eM := by
      rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      show eM (J x) ∈ Submodule.span ℂ (J '' Zg)
      rw [hop]
      exact Submodule.subset_span ⟨_, h3 x hx, rfl⟩
    exact this hy
  have hfix : ∀ y ∈ LinearMap.range eM, eM y = y := by
    rintro _ ⟨y, rfl⟩
    exact congrArg (fun f : M →ₗ[ℂ] M => f y) hid
  have hZ : Kerᗮ ⊓ LinearMap.range eM = Submodule.span ℂ (J '' Zg) := by
    apply le_antisymm
    · rintro y ⟨hy, hy'⟩
      rw [← hfix y hy']
      exact hmap y hy
    · rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨h1 x (h4 hx), J x, by rw [hop, h5 x hx]⟩
  refine ⟨hZ, fun y => ?_⟩
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [hZ]
    exact hmap _ (Submodule.starProjection_apply_mem _ _)
  · rintro w ⟨hw, hw'⟩
    rw [inner_sub_left, hsa, hfix w hw', ← inner_sub_left]
    exact Submodule.starProjection_inner_eq_zero _ _ hw
end GlobalTheory.Mem.LiftForms

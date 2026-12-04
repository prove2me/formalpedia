-- Prove2me | solution 1 for GlobalTheory.HeightCounting.multV_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:56:50.776237+00:00
-- url     : https://prove2.me/submissions/3c3bc56e-977e-4b7d-bd67-57e415f21f5f

import Mathlib
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_71.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxUnramifiedSubfieldConjIff
import Theorems.hex_b6.hex_f9.Thm_GlobalTheory_HeightCounting_finrank_eq_of_mem_iff
import Theorems.hex_0e.hex_3b.Thm_GlobalTheory_HeightCounting_mem_FilV_iff
import Theorems.hex_9c.hex_71.Thm_GlobalTheory_HeightCounting_mem_DdRE_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open GlobalTheory GlobalTheory.HeightCounting
variable {l : ℕ} [Fact l.Prime]
variable (P : LocPrime l) (g : GQ l) {K₁ K₂ : FinExt l} (hK : ∀ x, x ∈ K₁.1 ↔ g x ∈ K₂.1)
include hK
variable {LL : Type} [Field LL] [Algebra ℚ_[l] LL] {V : Type} [AddCommGroup V] [Module LL V] [Module ℚ_[l] V]
  [IsScalarTower ℚ_[l] LL V] {ρ₁ : Representation LL ↥(GK K₁) V} {ρ₂ : Representation LL ↥(GK K₂) V}
variable (hρ : ∀ (σ₁ : ↥(GK K₁)) (σ₂ : ↥(GK K₂)), (σ₂ : GQ l) * g = g * σ₁ → ρ₁ σ₁ = ρ₂ σ₂)
include hρ
namespace GlobalTheory.HeightCounting
theorem _root_.solution (τ : ↥K₂.1 →ₐ[ℚ_[l]] LL) (a : ℤ) :
    multV (P.PD K₁) ρ₁ (τ.comp (conjField g hK).toAlgHom) a = multV (P.PD K₂) ρ₂ τ a := by
  have h : ∀ a, finrank LL ↥(FildR (P.PD K₁) ρ₁ (τ.comp (conjField g hK).toAlgHom) a) =
      finrank LL ↥(FildR (P.PD K₂) ρ₂ τ a) := fun a =>
    finrank_eq_of_mem_iff (rightCongr LL V (P.actQdR g).toLinearEquiv) _ _ fun x =>
      and_congr (mem_DdRE_iff P g hK hρ τ x) (mem_FilV_iff P g K₁ K₂ a x)
  unfold multV
  rw [h, h]
end GlobalTheory.HeightCounting

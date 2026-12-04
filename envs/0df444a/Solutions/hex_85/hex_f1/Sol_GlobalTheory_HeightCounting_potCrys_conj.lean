-- Prove2me | solution 1 for GlobalTheory.HeightCounting.potCrys_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:19:57.10781+00:00
-- url     : https://prove2.me/submissions/71fc2ab3-0a01-4d9e-b183-3377396f7e0c

import Mathlib
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_71.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxUnramifiedSubfieldConjIff
import Theorems.hex_e4.hex_7f.Thm_GlobalTheory_HeightCounting_isCrys_iff
import Theorems.hex_2e.hex_ed.Thm_GlobalTheory_Pst_IsPst_finiteDimensional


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
theorem _root_.solution (K' : FinExt l) (h : K₁.1 ≤ K'.1)
    (hc : IsCrys (P.PD K') (ρ₁.comp (Subgroup.inclusion (GK_le h)))) :
    ∃ (K'' : FinExt l) (h' : K₂.1 ≤ K''.1), IsCrys (P.PD K'') (ρ₂.comp (Subgroup.inclusion (GK_le h'))) := by
  have := K'.2
  let K'' : FinExt l := ⟨K'.1.map g.toAlgHom,
    (IntermediateField.equivMap K'.1 g.toAlgHom).toLinearEquiv.finiteDimensional⟩
  have hK' : ∀ x, x ∈ K'.1 ↔ g x ∈ K''.1 := fun x =>
    ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, e⟩ => (g.injective e : y = x) ▸ hy⟩
  have h' : K₂.1 ≤ K''.1 := fun y hy => by
    rw [← g.apply_symm_apply y] at hy ⊢
    exact (hK' _).1 (h ((hK _).2 hy))
  exact ⟨K'', h', (isCrys_iff P g hK' fun σ₁ σ₂ e =>
    hρ (Subgroup.inclusion (GK_le h) σ₁) (Subgroup.inclusion (GK_le h') σ₂) e).1 hc⟩
end GlobalTheory.HeightCounting

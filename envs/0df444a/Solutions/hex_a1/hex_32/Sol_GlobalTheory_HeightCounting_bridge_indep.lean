-- Prove2me | solution 1 for GlobalTheory.HeightCounting.bridge_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:40:26.151317+00:00
-- url     : https://prove2.me/submissions/f9386c43-b09d-4e01-b906-4c452cbdc339

import Mathlib
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_71.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxUnramifiedSubfieldConjIff
import Theorems.hex_b6.hex_f9.Thm_GlobalTheory_HeightCounting_finrank_eq_of_mem_iff
import Theorems.hex_a2.hex_c3.Thm_GlobalTheory_HeightCounting_mem_DdR_iff
import Theorems.hex_e4.hex_7f.Thm_GlobalTheory_HeightCounting_isCrys_iff
import Theorems.hex_7f.hex_04.Thm_GlobalTheory_HeightCounting_multV_eq
import Theorems.hex_85.hex_f1.Thm_GlobalTheory_HeightCounting_potCrys_conj
import Theorems.hex_23.hex_18.Thm_GlobalTheory_HeightCounting_exists_conj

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
namespace GlobalTheory.HeightCounting
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω) (O₁ O₂ : Type) [CommRing O₁] [Algebra ℤ_[l] O₁] [TopologicalSpace O₁] [CommRing O₂] [Algebra ℤ_[l] O₂] [TopologicalSpace O₂] (B₁ : LocBridge l E Ω (Dec (F := E) A) O₁) (B₂ : LocBridge l E Ω (Dec (F := E) A) O₂), GlobalTheory.Pst.Induces B₁ → GlobalTheory.Pst.Induces B₂ → ∀ (L : Loc.FinExt l), B₁.LL.1 ≤ L.1 → ∀ (m : ℕ) (r : ↥(Dec (F := E) A) →* GL (Fin m) ↥L.1), (B₁.IsCrysE P L r ↔ B₂.IsCrysE P L r) ∧ (B₁.IsdRE P L r ↔ B₂.IsdRE P L r) ∧ (B₁.IsPotCrysE P L r ↔ B₂.IsPotCrysE P L r) ∧ ∀ (τ : E →+* Loc.Om l) (τ₂ : ↥B₂.Kw.1 →ₐ[ℚ_[l]] ↥L.1), GlobalTheory.Pst.IsInduced B₂ τ τ₂ → ∃ τ₁ : ↥B₁.Kw.1 →ₐ[ℚ_[l]] ↥L.1, GlobalTheory.Pst.IsInduced B₁ τ τ₁ ∧ ∀ a : ℤ, B₁.multE P L r τ₁ a = B₂.multE P L r τ₂ a := by
  intro l _ P E Ω _ _ _ _ _ A O₁ O₂ _ _ _ _ _ _ B₁ B₂ h₁ h₂ L _ m r
  obtain ⟨g, hg, hK, he⟩ := exists_conj B₁ B₂ h₁ h₂
  obtain ⟨g', -, hK', he'⟩ := exists_conj B₂ B₁ h₂ h₁
  have hρ : ∀ (σ₁ : ↥(GK B₁.Kw)) (σ₂ : ↥(GK B₂.Kw)), (σ₂ : GQ l) * g = g * σ₁ →
      B₁.repE L r σ₁ = B₂.repE L r σ₂ := fun σ₁ σ₂ e =>
    congrArg (fun σ => Matrix.toLinAlgEquiv' (r σ : Matrix (Fin m) (Fin m) ↥L.1)) (he σ₁ σ₂ e)
  have hρ' : ∀ (σ₂ : ↥(GK B₂.Kw)) (σ₁ : ↥(GK B₁.Kw)), (σ₁ : GQ l) * g' = g' * σ₂ →
      B₂.repE L r σ₂ = B₁.repE L r σ₁ := fun σ₂ σ₁ e =>
    congrArg (fun σ => Matrix.toLinAlgEquiv' (r σ : Matrix (Fin m) (Fin m) ↥L.1)) (he' σ₂ σ₁ e)
  refine ⟨isCrys_iff P g hK hρ, ?_, ⟨fun ⟨K', h, hc⟩ => potCrys_conj P g hK hρ K' h hc,
    fun ⟨K', h, hc⟩ => potCrys_conj P g' hK' hρ' K' h hc⟩, fun τ τ₂ hτ =>
      ⟨τ₂.comp (conjField g hK).toAlgHom, fun x => ?_, multV_eq P g hK hρ τ₂⟩⟩
  · rw [LocBridge.IsdRE, LocBridge.IsdRE, finrank_eq_of_mem_iff _ _ _ (mem_DdR_iff P g hK hρ),
      (conjField g hK).toLinearEquiv.finrank_eq]
  · rw [hτ x]
    exact congrArg (fun y => ((τ₂ y : ↥L.1) : Om l)) (Subtype.ext (hg _).symm)
end GlobalTheory.HeightCounting

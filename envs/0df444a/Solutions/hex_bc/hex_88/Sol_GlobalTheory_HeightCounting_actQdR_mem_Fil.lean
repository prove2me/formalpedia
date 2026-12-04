-- Prove2me | solution 1 for GlobalTheory.HeightCounting.actQdR_mem_Fil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:01:41.491653+00:00
-- url     : https://prove2.me/submissions/c1d4c124-faae-442a-80aa-eedc4dcfaaae

import Mathlib
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_71.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxUnramifiedSubfieldConjIff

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
omit hK
namespace GlobalTheory.HeightCounting
theorem _root_.solution (K K' : FinExt l) (a : ℤ) {b : P.R.BdR} (hb : b ∈ (P.PD K).Fil a) :
    P.actQdR g b ∈ (P.PD K').Fil a := by
  obtain ⟨K₀, hg⟩ : ∃ K₀ : FinExt l, g ∈ GK K₀ := by
    refine ⟨⟨⊥, inferInstance⟩, ?_⟩
    rw [GK, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 hx
    exact g.commutes c
  have h1 : b ∈ (P.PD K₀).Fil a := by
    rw [← SetLike.mem_coe, P.PD_Fil K₀ K]; exact hb
  have h2 := (P.PD K₀).Fil_G ⟨g, hg⟩ a b h1
  rw [P.PD_actdR, ← SetLike.mem_coe, P.PD_Fil K₀ K'] at h2
  exact h2
end GlobalTheory.HeightCounting

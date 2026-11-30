-- Prove2me | solution 1 for GlobalTheory.InertiaLift.exists_smul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T14:37:16.271406+00:00
-- url     : https://prove2.me/submissions/98cadec4-7533-401b-ac75-8353923cbb52

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_e8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteGaloisInertiaLiftsAbsoluteInertiaRat
import Theorems.hex_32.hex_17.Thm_ReciprocityTheory_Gal_continuousSMul_intCl
import Theorems.hex_27.hex_ac.Thm_ReciprocityTheory_Gal_eq_of_valuation_lt_one_iff
import Theorems.hex_10.hex_8f.Thm_ReciprocityTheory_Gal_isInvariant_intCl
import Theorems.hex_83.hex_e8.Thm_ReciprocityTheory_Gal_primeBelow_smul
import Theorems.hex_63.hex_9c.Thm_ReciprocityTheory_Gal_smul_valuation_lt_one_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.style.haveILetI false
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField Pointwise
open GlobalTheory GlobalTheory.InertiaLift
variable {F Ω : Type*} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
namespace GlobalTheory.InertiaLift
theorem _root_.solution {A A' : ValuationSubring Ω}
    (h : ∀ x : 𝓞 F, A.valuation (algebraMap F Ω x) < 1 ↔ A'.valuation (algebraMap F Ω x) < 1) :
    ∃ g : Ω ≃ₐ[F] Ω, ∀ y, A'.valuation (g y) < 1 ↔ A.valuation y < 1 := by
  letI : TopologicalSpace (IntCl F Ω) := ⊥
  haveI : DiscreteTopology (IntCl F Ω) := ⟨rfl⟩
  haveI := continuousSMul_intCl F Ω
  haveI := isInvariant_intCl F Ω
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := 𝓞 F)
    (G := Ω ≃ₐ[F] Ω) (primeBelow (F := F) A) (primeBelow (F := F) A')
    (by
      ext x
      rw [Ideal.under, Ideal.under, Ideal.mem_comap, Ideal.mem_comap, mem_primeBelow,
        mem_primeBelow]
      exact h x)
  have e : g • A = A' := by
    refine eq_of_valuation_lt_one_iff F fun b hb => ?_
    let b' : IntCl F Ω := ⟨b, hb.tower_top⟩
    change b' ∈ primeBelow (F := F) (g • A) ↔ b' ∈ primeBelow (F := F) A'
    rw [primeBelow_smul, hg]
  refine ⟨g, fun y => ?_⟩
  rw [← e, smul_valuation_lt_one_iff]
  have : (g⁻¹ : Ω ≃ₐ[F] Ω) (g y) = y := g.symm_apply_apply y
  rw [this]
end GlobalTheory.InertiaLift

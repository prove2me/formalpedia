-- Prove2me | solution 1 for GlobalTheory.RightEnd.embed_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:03:39.481297+00:00
-- url     : https://prove2.me/submissions/fd31bc07-a081-4451-bc2c-698687c275c4

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_51.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacquetModuleMapInjectiveOfInjective
import Definitions.hex_4d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleRestrictionMirabolicRight
import Theorems.hex_a1.hex_17.Thm_GlobalTheory_RightEnd_aeval_eigen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.RightEnd
open Polynomial
variable {G V Y : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
namespace GlobalTheory.RightEnd
theorem _root_.solution {ρ : Representation ℂ G V} (B A : Subrepresentation ρ)
    (z : G) (c : ℂ) (j : Y →ₗ[ℂ] V) (hj : Function.Injective j) (hz : ∀ y, ρ z (j y) = c • j y)
    (q₁ q₂ : ℂ[X]) (h₁ : q₁.eval c ≠ 0) (h₂ : q₂.eval c ≠ 0)
    (k₁ : ∀ w ∈ A.toSubmodule, aeval (ρ z) q₁ w = 0) (k₂ : ∀ w, aeval (ρ z) q₂ w ∈ B.toSubmodule) :
    ∃ j' : Y →ₗ[ℂ] (B.toSubmodule ⧸ A.toSubmodule.comap B.toSubmodule.subtype),
      Function.Injective j' ∧ ∀ g y y', j y' = ρ g (j y) → j' y' = subQuot B A g (j' y) := by
  have hB : ∀ y, j y ∈ B.toSubmodule := fun y => by
    have := k₂ (j y)
    rw [aeval_eigen _ c _ (hz y)] at this
    exact (B.toSubmodule.smul_mem_iff h₂).1 this
  refine ⟨Submodule.mkQ _ ∘ₗ LinearMap.codRestrict _ j hB,
    (injective_iff_map_eq_zero _).2 fun y hy => ?_, fun g y y' h => ?_⟩
  · have h3 := k₁ (j y)
      ((Submodule.Quotient.mk_eq_zero (A.toSubmodule.comap B.toSubmodule.subtype)).1 hy)
    rw [aeval_eigen _ c _ (hz y)] at h3
    exact (map_eq_zero_iff _ hj).1 ((smul_eq_zero.1 h3).resolve_left h₁)
  · exact congrArg Submodule.Quotient.mk (Subtype.ext h)
end GlobalTheory.RightEnd

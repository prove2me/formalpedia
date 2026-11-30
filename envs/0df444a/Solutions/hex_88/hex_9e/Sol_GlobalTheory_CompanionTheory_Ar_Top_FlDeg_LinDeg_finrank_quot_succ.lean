-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.FlDeg.LinDeg.finrank_quot_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:22:49.407314+00:00
-- url     : https://prove2.me/submissions/3f647947-3705-4ab1-9e5f-d19b64184f7e

import Mathlib
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_48.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_InhDivCycleOfSuppEmpty
import Definitions.hex_8a.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FieldIntersectionLinearDegreeOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.FlDeg GlobalTheory.CompanionTheory.Ar.Top.FlDeg.LinDeg
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1
variable {σ : Type*} [Fintype σ] {F : Type*} [Field F]
variable [DecidableEq σ]
namespace GlobalTheory.CompanionTheory.Ar.Top.FlDeg.LinDeg
theorem _root_.solution (U : Submodule F (σ → F)) {e : σ → F} (h : e ∉ U) :
    Module.finrank F ((σ → F) ⧸ (U ⊔ Submodule.span F {e})) + 1 =
      Module.finrank F ((σ → F) ⧸ U) := by
  have he : e ≠ 0 := fun h0 => h (h0 ▸ U.zero_mem)
  have h1 := Submodule.finrank_quotient_add_finrank U
  have h2 := Submodule.finrank_quotient_add_finrank (U ⊔ Submodule.span F {e})
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span F {e})
  have h4 : U ⊓ Submodule.span F {e} = ⊥ :=
    ((Submodule.disjoint_span_singleton' he).2 h).eq_bot
  rw [h4, finrank_bot, finrank_span_singleton he] at h3
  omega
end GlobalTheory.CompanionTheory.Ar.Top.FlDeg.LinDeg

-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.FlDeg.LinDeg.lin_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:11:08.122527+00:00
-- url     : https://prove2.me/submissions/f5c7fec6-01bc-41c0-9627-28d11bac532e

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
theorem _root_.solution (U : Submodule F (σ → F)) (p : σ) :
    lin (U ⊔ Submodule.span F {(Pi.single p (1 : F) : σ → F)}) = lin U ⊔ Ideal.span {X p} := by
  refine le_antisymm (Ideal.span_le.2 ?_) (sup_le (Ideal.span_mono (Set.image_mono ?_)) ?_)
  · rintro _ ⟨c, hc, rfl⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hc
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv
    rw [map_add, map_smul, linForm_single, smul_eq_C_mul]
    exact add_mem (Ideal.mem_sup_left (linForm_mem hu))
      (Ideal.mul_mem_left _ _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
  · exact SetLike.coe_subset_coe.2 le_sup_left
  · rw [Ideal.span_singleton_le_iff_mem, ← linForm_single (F := F) p]
    exact linForm_mem (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
end GlobalTheory.CompanionTheory.Ar.Top.FlDeg.LinDeg

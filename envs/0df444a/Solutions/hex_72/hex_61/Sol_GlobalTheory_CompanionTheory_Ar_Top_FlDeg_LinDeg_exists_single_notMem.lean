-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.FlDeg.LinDeg.exists_single_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:10:53.743147+00:00
-- url     : https://prove2.me/submissions/64e61998-a0ee-40f2-be9f-2c860e70a2fc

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
variable {F : Type*} [Field F] {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.Top.FlDeg.LinDeg
theorem _root_.solution [DecidableEq (Σ k, ι k)] (U : Submodule F ((Σ k, ι k) → F))
    (hd : 0 < Module.finrank F (((Σ k, ι k) → F) ⧸ U)) :
    ∃ q : Σ k, ι k, (Pi.single q (1 : F) : (Σ k, ι k) → F) ∉ U := by
  by_contra hcon
  push_neg at hcon
  have htop : U = ⊤ := by
    refine (Submodule.eq_top_iff').2 fun c => ?_
    rw [eq_sum_single c]
    exact U.sum_mem fun p _ => U.smul_mem _ (hcon p)
  subst htop
  have : Subsingleton (((Σ k, ι k) → F) ⧸ (⊤ : Submodule F ((Σ k, ι k) → F))) :=
    Submodule.Quotient.subsingleton_iff.2 rfl
  rw [Module.finrank_zero_of_subsingleton] at hd
  exact lt_irrefl _ hd
end GlobalTheory.CompanionTheory.Ar.Top.FlDeg.LinDeg

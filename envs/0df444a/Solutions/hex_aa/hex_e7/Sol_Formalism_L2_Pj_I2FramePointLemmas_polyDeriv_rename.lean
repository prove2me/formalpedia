-- Prove2me | solution 1 for Formalism.L2.Pj.I2FramePointLemmas.polyDeriv_rename
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T12:45:09.044368+00:00
-- url     : https://prove2.me/submissions/57b4a259-a7f9-45db-bc84-bb0adeb25ad2

import Definitions.hex_d2.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyHolds
import Definitions.hex_0d.hex_06.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ContDiffOfDifferentiableFd
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
import Definitions.hex_a0.hex_1f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ContDiffAtOfDiff
import Theorems.hex_86.hex_1b.Thm_P2M_Formalism_L2_Pj_I2FramePointLemmas_polyDeriv_eq_mD__066639ad9823

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.I2FramePointLemmas
open ReciprocityTheory.ChartRestriction.G.I2 ReciprocityTheory.ChartRestriction.G.PullbackSections NumberField
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace Formalism.L2.Pj.I2FramePointLemmas
theorem _root_.solution {θ : V → ℂ} {x : V} (hθ : ContDiffAt ℂ ω θ x) {ι κ : Type} (ρ : ι → κ)
    (hρ : Function.Injective ρ) (P : MvPolynomial ι ℂ) (v : κ → V) :
    polyDeriv (MvPolynomial.rename ρ P) v θ x = polyDeriv P (v ∘ ρ) θ x := by
  classical
  rw [polyDeriv_eq_mD' hθ, polyDeriv_eq_mD' hθ, MvPolynomial.support_rename_of_injective hρ,
    Finset.sum_image (fun a _ b _ h => Finsupp.mapDomain_injective hρ h)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_rename_mapDomain ρ hρ, ← Finsupp.toMultiset_map, Multiset.map_map]
end Formalism.L2.Pj.I2FramePointLemmas

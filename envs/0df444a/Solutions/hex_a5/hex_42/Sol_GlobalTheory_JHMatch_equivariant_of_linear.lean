-- Prove2me | solution 1 for GlobalTheory.JHMatch.equivariant_of_linear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:44:46.526885+00:00
-- url     : https://prove2.me/submissions/2fdc61cf-9bd0-416f-bce2-32fc15e1e2e7

import Mathlib
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistedModelAdmissibleCocycles
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_29.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSeriesOfExact
import Definitions.hex_6e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EquivariantOfLinear
import Theorems.hex_ff.hex_79.Thm_GlobalTheory_AdmLoc_SameSS_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.JHMatch
variable {k G : Type} [Field k] [Group G]
namespace GlobalTheory.JHMatch
theorem _root_.solution {M N : Type} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    {π : Representation k G M} {π' : Representation k G N}
    (f : π.asModule →ₗ[MonoidAlgebra k G] π'.asModule) :
    ∃ f' : M →ₗ[k] N, (∀ g x, f' (π g x) = π' g (f' x)) ∧
      ∀ x, f' (π.asModuleEquiv x) = π'.asModuleEquiv (f x) := by
  let u := (Representation.IntertwiningMap.equivLinearMapAsModule π π').symm f
  exact ⟨u.toLinearMap, fun g x => LinearMap.congr_fun (u.isIntertwining' g) x, fun _ => rfl⟩
end GlobalTheory.JHMatch

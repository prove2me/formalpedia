-- Prove2me | solution 1 for GlobalTheory.FunctorialityH2.cont_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:01:55.317374+00:00
-- url     : https://prove2.me/submissions/fcaf6e81-0de6-48c9-b531-73175c2c4c2e

import Mathlib
import Definitions.hex_09.hex_e1.Def_Formalism_WachLatticeTwists_LatticeDualFibres_FibreDualStable
import Definitions.hex_22.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BijectiveOfRetract

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
open GlobalTheory GlobalTheory.FunctorialityH2
variable {O : Type} [CommRing O] [TopologicalSpace O] [IsTopologicalRing O]
  {G : Type} [Group G] [TopologicalSpace G] (ε : G →* Oˣ) (z : H2 (twist ε O))
namespace GlobalTheory.FunctorialityH2
theorem _root_.solution {ι M M' : Type} [AddCommGroup M] [Module O M] [TopologicalSpace M]
    [AddCommGroup M'] [Module O M'] [TopologicalSpace M'] [IsTopologicalAddGroup M']
    (s : Finset ι) (u : ι → M →ₗ[O] M') (hu : ∀ j, Continuous (u j)) :
    Continuous ((∑ j ∈ s, u j : M →ₗ[O] M') : M → M') := by
  have := continuous_finset_sum s (fun j _ => hu j)
  convert this using 1; ext x; simp
end GlobalTheory.FunctorialityH2

-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.monomial_mem_Pol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:24:53.687381+00:00
-- url     : https://prove2.me/submissions/d6f88225-854d-4a7b-a047-c920a1c69898

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {K : Type*} [Field K] {ι : Type*} {r : ℕ}
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (d : ι → ℕ) (m : ι × Fin r →₀ ℕ) (c : K) (h : ∀ i, multideg m i = d i) :
    (monomial m c : MvPolynomial (ι × Fin r) K) ∈ Pol K r d := by
  unfold Pol
  rw [mem_restrictSupport_iff]
  intro m' hm'
  have := support_monomial_subset hm'
  rw [Finset.mem_singleton] at this
  subst this
  exact h
end Formalism.MainNotions.G.Joints

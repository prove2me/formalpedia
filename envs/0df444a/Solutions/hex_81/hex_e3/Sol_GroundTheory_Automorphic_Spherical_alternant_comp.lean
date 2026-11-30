-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.alternant_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:47:06.259377+00:00
-- url     : https://prove2.me/submissions/5afec1bd-7d62-400d-9722-bfd75f3f25f4

import Mathlib
import Definitions.hex_e1.hex_8d.Def_GroundTheory_AutomorphicForms_MacdonaldAlternant
import Definitions.hex_72.hex_51.Def_GroundTheory_AutomorphicForms_MacdonaldNormalization
import Theorems.hex_94.hex_11.Thm_GroundTheory_Automorphic_Spherical_antisymm_permAct


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical
open AddMonoidAlgebra Finset
variable {n : ℕ}
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution (μ : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) :
    alternant (μ ∘ σ) = Equiv.Perm.sign σ • alternant μ := by
  have : monomial (μ ∘ σ) = permAct σ⁻¹ (monomial μ) := by
    rw [permAct_monomial]
    rfl
  rw [alternant, this, antisymm_permAct, Equiv.Perm.sign_inv]
  rfl
end GroundTheory.Automorphic.Spherical

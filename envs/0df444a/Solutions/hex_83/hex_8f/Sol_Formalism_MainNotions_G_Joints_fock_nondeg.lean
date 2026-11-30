-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.fock_nondeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:54:46.473812+00:00
-- url     : https://prove2.me/submissions/24faf91a-896f-4743-8cc9-0df33fb9c6ce

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_55.hex_f1.Thm_Formalism_MainNotions_G_Joints_monomial_mem_Pol
import Theorems.hex_5c.hex_08.Thm_Formalism_MainNotions_G_Joints_fock_monomial_right
import Theorems.hex_fd.hex_fe.Thm_Formalism_MainNotions_G_Joints_expFact_ne_zero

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
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution {K : Type*} [Field K] [CharZero K] {ι : Type*} {r : ℕ} (d : ι → ℕ)
    (u u' : MvPolynomial (ι × Fin r) K) (hu : u ∈ Pol K r d) (hu' : u' ∈ Pol K r d)
    (h : ∀ G ∈ Pol K r d, fock u G = fock u' G) : u = u' := by
  ext m
  by_cases hm : ∀ i, multideg m i = d i
  · have h1 := h _ (monomial_mem_Pol d m 1 hm)
    rw [fock_monomial_right, fock_monomial_right] at h1
    exact mul_right_cancel₀ (Nat.cast_ne_zero.2 (expFact_ne_zero m)) h1
  · unfold Pol at hu hu'
    rw [mem_restrictSupport_iff] at hu hu'
    have a1 : u.coeff m = 0 := by
      by_contra hh; exact hm (hu (mem_support_iff.2 hh))
    have a2 : u'.coeff m = 0 := by
      by_contra hh; exact hm (hu' (mem_support_iff.2 hh))
    rw [a1, a2]
end Formalism.MainNotions.G.Joints

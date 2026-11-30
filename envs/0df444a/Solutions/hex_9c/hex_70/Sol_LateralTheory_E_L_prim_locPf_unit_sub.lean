-- Prove2me | solution 1 for LateralTheory.E.L_prim_locPf.unit_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:06:09.939783+00:00
-- url     : https://prove2.me/submissions/c7e47f81-f2a4-4e1e-be78-1f174b1201bd

import Definitions.hex_25.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumSpecPfEv
import Definitions.hex_25.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_LPrimLocPf
import Theorems.hex_f1.hex_f2.Thm_LateralTheory_E_L_prim_locPf_prim_isPrim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.L_prim_locPf
variable {q : ℕ} [NeZero q] {A : Type} [CommRing A]
namespace LateralTheory.E.L_prim_locPf
theorem _root_.solution (ζ : Prim q A) {j : ℕ} (hj0 : 0 < j) (hjq : j < q) : IsUnit (ζ.1 ^ j - 1) := by
  by_contra h
  obtain ⟨m, hm, hmem⟩ := exists_max_ideal_of_mem_nonunits h
  have hp := prim_isPrim (Ideal.Quotient.mk m) ζ
  have h0 : Ideal.Quotient.mk m (ζ.1 ^ j - 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hmem
  rw [map_sub, map_pow, map_one, sub_eq_zero] at h0
  exact hp.pow_ne_one_of_pos_of_lt (Nat.pos_iff_ne_zero.1 hj0) hjq h0
end LateralTheory.E.L_prim_locPf

-- Prove2me | solution 1 for LateralTheory.E.MulPf.Mul_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:32:56.529839+00:00
-- url     : https://prove2.me/submissions/d08da140-bf77-4a8d-b22a-99b990c6211e

import Definitions.hex_4e.hex_8a.Def_Development_EtaleCohomology_EtaleSheaves_TwTrivPf
import Definitions.hex_f9.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_UliftSmulEq
import Theorems.hex_af.hex_f8.Thm_LateralTheory_E_MulPf_sep
import Theorems.hex_55.hex_cb.Thm_LateralTheory_E_TwistTrivial_genRes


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
open LateralTheory LateralTheory.E LateralTheory.E.MulPf
namespace LateralTheory.E.MulPf
theorem _root_.solution (hG : Gen) (hL : LocGen) : LateralTheory.E.TwistTrivial.Mul := by
  intro q
  obtain ⟨μ, hnat, hgen⟩ := hG q
  refine ⟨μ, hnat, ?_⟩
  intro j k l k' h h' X ζ x
  obtain ⟨S, hS, hx⟩ := hL q j X ζ x
  refine sep S hS _ _ (fun Y f hf => ?_)
  obtain ⟨c, hc⟩ := hx f hf
  rw [hnat, hnat, LateralTheory.E.TwistTrivial.genRes, LateralTheory.E.TwistTrivial.genRes, hc, map_zsmul, hgen, map_zsmul, hgen]
end LateralTheory.E.MulPf

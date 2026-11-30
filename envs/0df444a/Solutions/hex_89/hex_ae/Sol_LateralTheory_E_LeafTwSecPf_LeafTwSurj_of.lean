-- Prove2me | solution 1 for LateralTheory.E.LeafTwSecPf.LeafTwSurj_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:04:21.147816+00:00
-- url     : https://prove2.me/submissions/872a0042-8291-4fe1-9e85-8e90f6d65f80

import Definitions.hex_18.hex_3d.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwSecPf
import Definitions.hex_f6.hex_79.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyExistsPrimitiveRootOfUnityOfInvertib
import Definitions.hex_f7.hex_71.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwSurjPf
import Theorems.hex_c9.hex_6d.Thm_LateralTheory_E_LeafTwSurjPf_mem_add
import Theorems.hex_ed.hex_df.Thm_LateralTheory_E_LeafTwSurjPf_mem_smul
import Theorems.hex_d3.hex_5b.Thm_LateralTheory_E_LeafTwSurjPf_mem_zero
import Theorems.hex_3d.hex_1e.Thm_LateralTheory_E_LeafTwSurjPf_mem_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.LeafTwSecPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafTwSecPf
namespace LateralTheory.E.LeafTwSecPf
theorem _root_.solution : LeafTwSurj := by
  intro q _ B _ ζ k
  constructor
  intro U s
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (twRel q k Γ(U.left, ⊤)) s
  induction x using Finsupp.induction_linear with
  | zero => exact LateralTheory.E.LeafTwSurjPf.mem_zero ζ k
  | add f g hf hg =>
    rw [Submodule.Quotient.mk_add]
    exact LateralTheory.E.LeafTwSurjPf.mem_add ζ k _ _ hf hg
  | single ξ c =>
    have h : Finsupp.single ξ c = c • Finsupp.single ξ (1 : ULift.{1} (ZMod q)) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h, Submodule.Quotient.mk_smul]
    exact LateralTheory.E.LeafTwSurjPf.mem_smul ζ k c _ (LateralTheory.E.LeafTwSurjPf.mem_single ζ k U ξ)
end LateralTheory.E.LeafTwSecPf

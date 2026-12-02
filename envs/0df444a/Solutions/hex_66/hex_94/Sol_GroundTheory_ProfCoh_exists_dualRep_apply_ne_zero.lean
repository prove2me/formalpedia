-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_dualRep_apply_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T11:06:29.398687+00:00
-- url     : https://prove2.me/submissions/a055f377-db09-4138-961d-a0f3b084f39c

import Mathlib
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_87.hex_ec.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_TensorHomZmodDualIsoZmodMulPairing
import Theorems.hex_32.hex_cc.Thm_GroundTheory_ProfCoh_zmod_exists_apply_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
attribute [local instance 3000] zmodULiftModule
variable {G : Type u} [Group G] {n : ℕ}
variable {D M : Rep.{u} (ULift.{u} ℤ) G}
namespace GroundTheory.ProfCoh
theorem _root_.solution [NeZero n] (hD : Nonempty (D ≃+ ZMod n))
    (hM : ∀ m : M, n • m = 0) {m : M} (hm : m ≠ 0) :
    ∃ f : M →ₗ[ULift.{u} ℤ] D, f m ≠ 0 := by
  obtain ⟨e⟩ := hD
  obtain ⟨χ, hχ⟩ := zmod_exists_apply_ne_zero hM hm
  refine ⟨(uliftIntLinearEquivAddHom M D).symm (e.symm.toAddMonoidHom.comp χ), fun h => hχ ?_⟩
  rw [uliftIntLinearEquivAddHom_symm_apply, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom, AddEquiv.map_eq_zero_iff] at h
  exact h
end GroundTheory.ProfCoh

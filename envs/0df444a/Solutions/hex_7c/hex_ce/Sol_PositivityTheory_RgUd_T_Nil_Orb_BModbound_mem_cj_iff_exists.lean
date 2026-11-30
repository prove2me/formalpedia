-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Nil.Orb.BModbound.mem_cj_iff_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:57:27.619711+00:00
-- url     : https://prove2.me/submissions/27dcae39-b9e7-4c9f-97f9-ec69fb88c29f

import Definitions.hex_5e.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusBounds_MemK
import Definitions.hex_36.hex_79.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusBounds_DetOfInjectiveEndo
import Theorems.hex_68.hex_56.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_adL_adL_inv
import Theorems.hex_a9.hex_ee.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_adL_inv_adL
import Theorems.hex_b0.hex_4d.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_mem_cj
import Theorems.hex_61.hex_a8.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_mem_lat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix Module ValuativeRel MeasureTheory GroundTheory.Automorphic.GLnLocal
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb PositivityTheory.RgUd.T.Nil.Orb.BModbound
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace PositivityTheory.RgUd.T.Nil.Orb.BModbound
theorem _root_.solution (g : GL (Fin n) k) (W : Submodule k (Matrix (Fin n) (Fin n) k))
    (hW : ∀ a ∈ W, adL g a ∈ W) (γ : ValueGroupWithZero k) (y : Matrix (Fin n) (Fin n) k) :
    y ∈ cj g (lat W γ) ↔ ∃ z : W, (z : Matrix (Fin n) (Fin n) k) ∈ lat W γ ∧
      ((LinearEquiv.ofInjectiveEndo _ (adL_restrict_inj g W hW) z : W) : Matrix (Fin n) (Fin n) k) = y := by
  rw [mem_cj]
  constructor
  · intro h
    refine ⟨⟨_, (mem_lat.1 h).1⟩, h, ?_⟩
    rw [LinearEquiv.coe_ofInjectiveEndo, LinearMap.coe_restrict_apply, adL_apply, adL_adL_inv]
  · rintro ⟨z, hz, rfl⟩
    rw [LinearEquiv.coe_ofInjectiveEndo, LinearMap.coe_restrict_apply, adL_apply, adL_inv_adL]
    exact hz
end PositivityTheory.RgUd.T.Nil.Orb.BModbound

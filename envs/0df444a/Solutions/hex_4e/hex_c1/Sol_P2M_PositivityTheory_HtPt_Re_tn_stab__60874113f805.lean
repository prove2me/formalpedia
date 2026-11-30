-- Prove2me | solution 1 for P2M_PositivityTheory_HtPt_Re_tn_stab__60874113f805
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:33:11.021833+00:00
-- url     : https://prove2.me/submissions/f4a3bd76-e312-4a5f-9221-eef18a5e68b7

import Definitions.hex_c4.hex_b2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ReBase
import Definitions.hex_a2.hex_9b.Def_ReciprocityTheory_DualLattices_CharTableIsUnit
import Definitions.hex_d1.hex_95.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ReProd
import Theorems.hex_0e.hex_44.Thm_PositivityTheory_HtPt_Re_tn_inl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix Kronecker
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Re
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
variable {N₁ : Type} [AddCommGroup N₁] [Fintype N₁] [DecidableEq N₁]
  {N₂ : Type} [AddCommGroup N₂] [Fintype N₂] [DecidableEq N₂]
namespace PositivityTheory.HtPt.Re
theorem _root_.solution (A₁ : HopfOrder (C := C) R N₁) (A₂ : HopfOrder (C := C) R N₂) :
    ∀ g ∈ tn A₁.carrier A₂.carrier,
      (fun z : N₁ × N₂ => g (z.1, 0)) ∈ tn A₁.carrier A₂.carrier := by
  intro g hg
  have h := Submodule.mem_map_of_mem
    (f := LinearMap.funLeft R C (AddMonoidHom.inl N₁ N₂ : N₁ → N₁ × N₂)) hg
  rw [tn_inl] at h
  convert mem_tn h A₂.one_mem using 1
  funext z
  simp
end PositivityTheory.HtPt.Re

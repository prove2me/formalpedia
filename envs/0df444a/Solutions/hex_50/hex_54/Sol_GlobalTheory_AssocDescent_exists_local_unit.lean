-- Prove2me | solution 1 for GlobalTheory.AssocDescent.exists_local_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:01:43.936011+00:00
-- url     : https://prove2.me/submissions/79688109-857f-41b1-bb2b-3eb39e3f155a

import Mathlib
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_2f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_LbIsoOfAssociatedGermsFlat
import Theorems.hex_79.hex_1f.Thm_GlobalTheory_AssocDescent_gs_id
import Theorems.hex_fc.hex_5e.Thm_GlobalTheory_AssocDescent_eq_of_gs_eq
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AssocDescent
variable {X Y : Scheme.{0}}
namespace GlobalTheory.AssocDescent
theorem _root_.solution [IsIntegral X] {V : X.Opens} (a b : Γ(X, V)) (x : X) (hx : x ∈ V)
    (h : Associated (gs (𝟙 X) x V a) (gs (𝟙 X) x V b)) :
    ∃ (W : X.Opens) (_ : W ≤ V) (_ : x ∈ W) (u : Γ(X, W)ˣ),
      ∀ y ∈ W, gs (𝟙 X) y V b = (gm (𝟙 X) y W u).val * gs (𝟙 X) y V a := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨U, hU, t, ht⟩ := X.presheaf.germ_exist (x := x) c.val
  have hxt : x ∈ X.basicOpen t := (X.mem_basicOpen t x hU).2 (by rw [ht]; exact c.isUnit)
  have hW : V ⊓ X.basicOpen t ≤ U := inf_le_right.trans (X.basicOpen_le t)
  have hxW : x ∈ V ⊓ X.basicOpen t := ⟨hx, hxt⟩
  have hu : IsUnit ((X.presheaf.map (homOfLE hW).op).hom t) :=
    X.toRingedSpace.isUnit_of_isUnit_germ _ _ fun y hy => by
      have e := (gs_id y _ hy _).symm.trans ((gs_res (𝟙 X) y hW hy t).trans (gs_id y _ (hW hy) t))
      exact e ▸ (X.mem_basicOpen t y (hW hy)).1 hy.2
  have e : (X.presheaf.map (homOfLE (inf_le_left : V ⊓ X.basicOpen t ≤ V)).op).hom b =
      hu.unit.val * (X.presheaf.map (homOfLE (inf_le_left : V ⊓ X.basicOpen t ≤ V)).op).hom a := by
    refine eq_of_gs_eq x _ hxW ?_
    rw [gs_mul _ x _ hxW, IsUnit.unit_spec, gs_res _ x _ hxW, gs_res _ x _ hxW, gs_res _ x _ hxW, ← hc,
      gs_id x U hU, mul_comm]
    exact congrArg (· * _) ht.symm
  refine ⟨V ⊓ X.basicOpen t, inf_le_left, hxW, hu.unit, fun y hy => ?_⟩
  have e' := congrArg (gs (𝟙 X) y _) e
  rwa [gs_mul _ y _ hy, gs_res _ y _ hy, gs_res _ y _ hy, gs_unit _ y _ hy] at e'
end GlobalTheory.AssocDescent

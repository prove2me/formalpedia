-- Prove2me | solution 1 for GlobalTheory.AmpleLocal.ratio_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:37:12.735262+00:00
-- url     : https://prove2.me/submissions/e708f193-9cf7-40f9-9793-8c59b569a26c

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOneAddKill
import Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RelAmpleOfLocallyOnBase
import Theorems.hex_70.hex_b8.Thm_GlobalTheory_AmpleLocal_sec_tr
import Theorems.hex_24.hex_64.Thm_GlobalTheory_AmpleLocal_loc_sv
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AmpleLocal
variable {X Y Z : Scheme.{0}}
variable {P : LB Y}
variable {γ : Y → P.ι} (hγ : ∀ y, y ∈ P.U (γ y))
include hγ
namespace GlobalTheory.AmpleLocal
theorem _root_.solution (s t : LB.Sec P) (r : Γ(Y, nonzeroLocus s)) :
    (∀ k, (Y.presheaf.map (homOfLE (inf_le_right : nonzeroLocus s ⊓ P.U k ≤ P.U k)).op).hom (t.f k) =
      (Y.presheaf.map (homOfLE (inf_le_left : nonzeroLocus s ⊓ P.U k ≤ nonzeroLocus s)).op).hom r *
        (Y.presheaf.map (homOfLE (inf_le_right : nonzeroLocus s ⊓ P.U k ≤ P.U k)).op).hom (s.f k)) ↔
    ∀ y ∈ nonzeroLocus s, gs (𝟙 Y) y _ r = (sv γ t * inv (sv γ s)) y := by
  constructor
  · intro H y hy
    have hm : (𝟙 Y : Y ⟶ Y) y ∈ nonzeroLocus s ⊓ P.U (γ y) := ⟨hy, hγ y⟩
    have e := congrArg (gs (𝟙 Y) y _) (H (γ y))
    rw [gs_res _ y _ hm, gs_mul _ y _ hm, gs_res _ y _ hm, gs_res _ y _ hm] at e
    exact (Ring.eq_mul_inverse_iff_mul_eq _ _ _ ((loc_sv hγ s).unit hy)).2 e.symm
  · intro H k
    refine fn_ext fun y hy => ?_
    have e := (Ring.eq_mul_inverse_iff_mul_eq _ _ _ ((loc_sv hγ s).unit hy.1)).1 (H y hy.1)
    have hm : (𝟙 Y : Y ⟶ Y) y ∈ nonzeroLocus s ⊓ P.U k := hy
    rw [gs_res _ y _ hm, gs_mul _ y _ hm, gs_res _ y _ hm, gs_res _ y _ hm, sec_tr s y hy.2 (hγ y),
      sec_tr t y hy.2 (hγ y), mul_left_comm]
    exact congrArg _ e.symm
end GlobalTheory.AmpleLocal

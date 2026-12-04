-- Prove2me | solution 1 for GlobalTheory.HodgeCoh.HypF.toHyp_zero_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T17:08:01.592472+00:00
-- url     : https://prove2.me/submissions/d399877d-3ce9-4ae0-bf79-d65d82c91ac9

import Mathlib
import Definitions.hex_0e.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PullTotMemBTot
import Definitions.hex_80.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ConeClZeroBijective
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_3a.hex_53.Thm_GlobalTheory_CechDR_Hyp1_mk_surjective
import Theorems.hex_80.hex_54.Thm_GlobalTheory_CechDR_Hyp2_mk_surjective
import Theorems.hex_12.hex_ec.Thm_GlobalTheory_HodgeCoh_HypF_mk_eq_zero
import Theorems.hex_e0.hex_8e.Thm_GlobalTheory_HodgeCoh_HypF_mk_surjective
import Theorems.hex_fd.hex_51.Thm_GlobalTheory_HodgeCoh_Hyp_fil_zero
import Theorems.hex_8e.hex_73.Thm_GlobalTheory_HodgeCoh_Hyp_mk_eq_zero
import Theorems.hex_f3.hex_61.Thm_GlobalTheory_HodgeCoh_Hyp_mk_surjective
import Theorems.hex_12.hex_74.Thm_GlobalTheory_HodgeCoh_TotF_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory KaehlerDifferential
open GlobalTheory GlobalTheory.HodgeCoh
open GlobalTheory.CatCoh GlobalTheory.CechDR
universe v u
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C]
variable (F : C ⥤ CommAlgCat.{0} R)
namespace GlobalTheory.HodgeCoh
namespace HypF
theorem _root_.solution (n : ℕ) : Function.Bijective (HypF.toHyp F 0 n) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_,
    LinearMap.range_eq_top.1 (Hyp.fil_zero F n)⟩
  obtain ⟨c, rfl⟩ := HypF.mk_surjective F 0 n x
  have h : c.1 ∈ BTot F n := Hyp.mk_eq_zero.1 hx
  refine HypF.mk_eq_zero.2 ?_
  rcases n with _ | n
  · exact h
  · obtain ⟨e, he⟩ := h
    exact ⟨e, by rw [TotF_zero]; trivial, he⟩
end HypF
end GlobalTheory.HodgeCoh

-- Prove2me | solution 1 for GlobalTheory.ModelSum.UnionAmple.Part.exists_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:43:18.768968+00:00
-- url     : https://prove2.me/submissions/5f234908-5378-4b65-9fc1-32aca4538761

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_1a.hex_26.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasFramesOfAmpFrames
import Definitions.hex_92.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAmpleCechLineBundleDisjointUnionPushforward
import Theorems.hex_a2.hex_81.Thm_GlobalTheory_ModelSum_UnionAmple_gs_push
import Theorems.hex_37.hex_b7.Thm_GlobalTheory_ModelSum_UnionAmple_mem_wchart
import Theorems.hex_15.hex_d7.Thm_P2M_GlobalTheory_ModelSum_UnionAmple_gs_zero__bb402eacfa59
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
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
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.ModelSum
noncomputable section
open GlobalTheory GlobalTheory.ModelSum GlobalTheory.ModelSum.UnionAmple
variable {Z Z' : Scheme.{0}}
variable {f : Z' ⟶ Z} {A : LB Z'} {C : LB Z} {e : A.ι → C.ι}
namespace GlobalTheory.ModelSum.UnionAmple
namespace Part
theorem _root_.solution [IsOpenImmersion f] (h : Part f A C e) {d : ℕ} (s : H0 A d) (J : Fin 1 → C.ι) :
    ∃ t : Γ(Z, LB.wchart C (fun _ : Fin 1 => 𝟙 Z) J),
      (∀ i y, e i = J 0 → y ∈ A.U i → gs f y _ t = gs (𝟙 Z') y _ (s.f fun _ => i)) ∧
      ∀ x, x ∉ Set.range f → gs (𝟙 Z) x _ t = 0 := by
  by_cases hJ : ∃ i, e i = J 0
  · obtain ⟨i, hi⟩ := hJ
    have le : LB.wchart C (fun _ : Fin 1 => 𝟙 Z) J ≤ f ''ᵁ LB.wchart A (fun _ : Fin 1 => 𝟙 Z') fun _ => i := by
      intro x hx
      have hx' := (mem_wchart C J x).1 hx
      rw [← hi] at hx'
      obtain ⟨y, rfl⟩ := h.sub i x hx'
      exact ⟨y, (mem_wchart A _ y).2 ((h.mem i y).1 hx'), rfl⟩
    refine ⟨(Z.presheaf.map (homOfLE le).op).hom ((f.appIso _).inv.hom (s.f fun _ => i)), fun i' y hi' hy => ?_,
      fun x hx => dif_neg fun hx' => hx ?_⟩
    · obtain rfl : i' = i := h.inj (hi'.trans hi.symm)
      have hm : f y ∈ LB.wchart C (fun _ : Fin 1 => 𝟙 Z) J :=
        (mem_wchart C J _).2 (hi ▸ (h.mem i' y).2 hy)
      exact (gs_res f y le hm _).trans (gs_push f y ((mem_wchart A _ y).2 hy) _)
    · obtain ⟨y, -, hy⟩ := le hx'
      exact ⟨y, hy⟩
  · exact ⟨0, fun i y hi _ => (hJ ⟨i, hi⟩).elim, fun x _ => gs_zero' _ _ _⟩
end Part
end GlobalTheory.ModelSum.UnionAmple

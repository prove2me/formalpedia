-- Prove2me | solution 1 for GlobalTheory.ModelSum.UnionAmple.Part.exists_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:58:35.306582+00:00
-- url     : https://prove2.me/submissions/39237b2c-6a7e-4a33-ae24-a5cb403df4f1

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_1a.hex_26.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasFramesOfAmpFrames
import Definitions.hex_92.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAmpleCechLineBundleDisjointUnionPushforward
import Theorems.hex_59.hex_58.Thm_GlobalTheory_ModelSum_UnionAmple_gs_eq_stalkMap
import Theorems.hex_49.hex_35.Thm_GlobalTheory_ModelSum_UnionAmple_gs_id_of_gs
import Theorems.hex_37.hex_b7.Thm_GlobalTheory_ModelSum_UnionAmple_mem_wchart
import Theorems.hex_6a.hex_02.Thm_GlobalTheory_ModelSum_UnionAmple_Part_exists_local
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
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
theorem _root_.solution [IsOpenImmersion f] (h : Part f A C e) {d : ℕ} (s : H0 A d) :
    ∃ t : H0 C d, nonzeroLocus t = f ''ᵁ nonzeroLocus s := by
  choose t ht h0 using h.exists_local s
  refine ⟨⟨t, fun J J' => fn_ext fun x hx => ?_⟩, ?_⟩
  · by_cases hf : x ∈ Set.range f
    · obtain ⟨y, rfl⟩ := hf
      apply gs_id_of_gs f y hx
      have h1 := (mem_wchart C J _).1 hx.1
      have h2 := (mem_wchart C J' _).1 hx.2
      obtain ⟨i, hi⟩ := h.surj _ y h1
      obtain ⟨i', hi'⟩ := h.surj _ y h2
      have k1 : y ∈ A.U i := (h.mem i y).1 (hi ▸ h1)
      have k2 : y ∈ A.U i' := (h.mem i' y).1 (hi' ▸ h2)
      have w1 := (mem_wchart A (fun _ => i) y).2 k1
      have w2 := (mem_wchart A (fun _ => i') y).2 k2
      have hm : (𝟙 Z' : Z' ⟶ Z') y ∈ LB.wchart A (fun _ : Fin 1 => 𝟙 Z') (fun _ => i) ⊓
        LB.wchart A (fun _ : Fin 1 => 𝟙 Z') (fun _ => i') := ⟨w1, w2⟩
      have c := congrArg (gs (𝟙 Z') y _) (s.compat (fun _ => i) (fun _ => i'))
      have c' := (gs_res (𝟙 Z') y inf_le_left hm _).symm.trans (c.trans ((gs_mul _ y _ hm _ _).trans
        (congrArg₂ (· * ·) ((gs_unit _ y _ hm _).trans
          (congrArg Units.val (gm_linComb A _ _ (𝟙 Z') y _ _ w1 w2))) (gs_res (𝟙 Z') y inf_le_right hm _))))
      refine ((gs_res f y inf_le_left hx _).trans (ht J i y hi k1)).trans (c'.trans (Eq.symm ?_))
      refine (gs_mul f y _ hx _ _).trans (congrArg₂ (· * ·) ((gs_unit f y _ hx _).trans
        (congrArg Units.val ((gm_linComb C _ _ f y J J' hx.1 hx.2).trans ?_)))
        ((gs_res f y inf_le_right hx _).trans (ht J' i' y hi' k2)))
      refine Finset.prod_congr rfl fun k _ => congrArg (· ^ (d : ℤ)) ?_
      obtain rfl : k = 0 := Subsingleton.elim _ _
      rw [Category.comp_id, Category.comp_id, ← hi, ← hi']
      exact h.g i i' y k1 k2
    · refine ((gs_res _ x inf_le_left hx _).trans (h0 J x hf)).trans (Eq.symm ?_)
      refine (gs_mul _ x _ hx _ _).trans ?_
      exact mul_eq_zero_of_right _ ((gs_res _ x inf_le_right hx _).trans (h0 J' x hf))
  · have key : ∀ (J : Fin 1 → C.ι) (y : Z'), f y ∈ LB.wchart C (fun _ : Fin 1 => 𝟙 Z) J →
        (f y ∈ Z.basicOpen (t J) ↔ IsUnit (gs f y _ (t J))) := fun J y hy => by
      rw [gs_eq_stalkMap f y _ hy, isUnit_map_iff, gs_eq (𝟙 Z) (f y) _ hy]
      exact Z.mem_basicOpen _ _ hy
    have key' : ∀ (j : Fin 1 → A.ι) (y : Z') (hy : y ∈ LB.wchart A (fun _ : Fin 1 => 𝟙 Z') j),
        (y ∈ Z'.basicOpen (s.f j) ↔ IsUnit (gs (𝟙 Z') y _ (s.f j))) := fun j y hy => by
      exact (Z'.mem_basicOpen _ _ hy).trans (iff_of_eq (congrArg IsUnit (gs_eq (𝟙 Z') y _ hy (s.f j)).symm))
    ext x
    constructor
    · intro hx
      obtain ⟨J, hJ⟩ := Opens.mem_iSup.1 hx
      have hw : x ∈ LB.wchart C (fun _ : Fin 1 => 𝟙 Z) J := Z.basicOpen_le _ hJ
      by_cases hf : x ∈ Set.range f
      · obtain ⟨y, rfl⟩ := hf
        have h1 := (mem_wchart C J _).1 hw
        obtain ⟨i, hi⟩ := h.surj _ y h1
        have k1 : y ∈ A.U i := (h.mem i y).1 (hi ▸ h1)
        have u := (key J y hw).1 hJ
        rw [ht J i y hi k1] at u
        exact ⟨y, Opens.mem_iSup.2 ⟨fun _ => i, (key' _ y ((mem_wchart A _ y).2 k1)).2 u⟩, rfl⟩
      · have u : IsUnit (gs (𝟙 Z) x _ (t J)) := by
          rw [gs_eq (𝟙 Z) x _ hw]
          exact (Z.mem_basicOpen _ _ hw).1 hJ
        rw [h0 J x hf] at u
        exact (not_isUnit_zero u).elim
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨j, hj⟩ := Opens.mem_iSup.1 hy
      obtain ⟨i, rfl⟩ : ∃ i, j = fun _ => i := ⟨j 0, funext fun k => congrArg j (Subsingleton.elim _ _)⟩
      have hw : y ∈ LB.wchart A (fun _ : Fin 1 => 𝟙 Z') (fun _ => i) := Z'.basicOpen_le _ hj
      have k1 : y ∈ A.U i := (mem_wchart A _ y).1 hw
      have u := (key' _ y hw).1 hj
      rw [← ht (fun _ => e i) i y rfl k1] at u
      exact Opens.mem_iSup.2 ⟨fun _ => e i, (key _ y ((mem_wchart C _ _).2 ((h.mem i y).2 k1))).2 u⟩
end Part
end GlobalTheory.ModelSum.UnionAmple

-- Prove2me | solution 1 for CrystallineSemistableComparison.Auxfi.s0b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:14:37.106997+00:00
-- url     : https://prove2.me/submissions/4310ad84-837c-4984-8cc7-60b3803e4ee3

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Definitions.hex_85.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_FaceMapCompSuccAboveCastSucc
import Definitions.hex_ba.hex_a0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechDesc
import Definitions.hex_27.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechDifferentialOneInclusion
import Theorems.hex_89.hex_c9.Thm_CrystallineSemistableComparison_Auxfi_map_iso_inj
import Theorems.hex_1e.hex_40.Thm_CrystallineSemistableComparison_Auxfi_map_iso_surj
import Theorems.hex_39.hex_57.Thm_CrystallineSemistableComparison_Auxfi_cechDifferential_zero
import Theorems.hex_34.hex_4d.Thm_CrystallineSemistableComparison_Auxfi_cmk
import Theorems.hex_83.hex_63.Thm_CrystallineSemistableComparison_Auxfi_c_eq
import Theorems.hex_b0.hex_8c.Thm_CrystallineSemistableComparison_Auxfi_cechDifferential_one_inclusion
import Theorems.hex_d7.hex_57.Thm_CrystallineSemistableComparison_P_initial


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.Auxfi
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {T : Type u'} [Category.{v'} T] (j : T ⥤ C)
  (F : C ⥤ ModuleCat.{w} R)
namespace CrystallineSemistableComparison.Auxfi
theorem _root_.solution (I : Ideal R) {A : C} (P : Powers j A) (hG : P.Good j F I)
    (h0a : ∀ s ∈ I, InjUpTo s (ptsAug j F (P.K 2))) (a : R) (ha : a ∈ I) :
    ExactUpTo (a ^ 3) (ptsAug j F A) (d (elF (pts j A) (j ⋙ F)) 0) := by
  intro c hc
  obtain ⟨hsurj, hex, t0, g, hg, halm⟩ := hG
  let Φ := (elMor (pmap j P) (j ⋙ F)).hom
  have hc' : d (elF (pts j P.B) (j ⋙ F)) 0 (Φ.f 0 c) = 0 := by
    rw [Φ.comm, show (cx (elF (pts j A) (j ⋙ F))).d 0 c = 0 from hc, map_zero]
  have hI := initB j t0 g hg
  obtain ⟨m, hm⟩ := (CrystallineSemistableComparison.P.initial (elF (pts j P.B) (j ⋙ F)) _ hI).2.2.1 _ hc'
  obtain ⟨b, hb⟩ := (halm a ha).2 (show F.obj (j.obj t0) from m)
  have key : ∀ (t : T) (y : P.B ⟶ j.obj t), (F.map y).hom b =
      a • c (ComposableArrows.mk₀ ((pts j A).elementsMk t (P.f ≫ y))) := by
    intro t y
    let ψ := hI.to ((pts j P.B).elementsMk t y)
    have hψ : g ≫ j.map ψ.1 = y := ψ.2
    have e1 := congrFun hm (ComposableArrows.mk₀ ((pts j P.B).elementsMk t y))
    rw [one_smul] at e1
    change (F.map (j.map ψ.1)).hom m = c (ComposableArrows.mk₀ ((pts j P.B).elementsMk t y) ⋙ CategoryOfElements.map (pmap j P)) at e1
    have e2 : ComposableArrows.mk₀ ((pts j P.B).elementsMk t y) ⋙ CategoryOfElements.map (pmap j P) =
        ComposableArrows.mk₀ ((pts j A).elementsMk t (P.f ≫ y)) := ComposableArrows.ext₀ rfl
    have e3 : HEq (c (ComposableArrows.mk₀ ((pts j P.B).elementsMk t y) ⋙ CategoryOfElements.map (pmap j P)))
        (c (ComposableArrows.mk₀ ((pts j A).elementsMk t (P.f ≫ y)))) := by rw [e2]
    rw [← e1.trans (eq_of_heq e3)]
    have e4 : (F.map y).hom b = (F.map (j.map ψ.1)).hom ((F.map g).hom b) := by
      rw [← ModuleCat.comp_apply, ← F.map_comp, hψ]
    rw [e4, hb]
    exact map_smul _ _ _
  have hb1 : ptsAug j F (P.K 2) (P.dK j F 1 ((F.map (P.ι 1 0)).hom b)) = 0 := by
    rw [cechDifferential_one_inclusion]
    funext s
    rw [cmk _ s]
    change (F.map (s.obj 0).2).hom ((F.map (P.ι 2 1)).hom b - (F.map (P.ι 2 0)).hom b) = 0
    rw [map_sub, ← ModuleCat.comp_apply, ← F.map_comp, ← ModuleCat.comp_apply, ← F.map_comp, key, key,
      c_eq j F c _ (by rw [← Category.assoc, P.w] : P.f ≫ P.ι 2 1 ≫ (s.obj 0).2 = P.a 2 ≫ (s.obj 0).2),
      c_eq j F c _ (by rw [← Category.assoc, P.w] : P.f ≫ P.ι 2 0 ≫ (s.obj 0).2 = P.a 2 ≫ (s.obj 0).2), sub_self]
  have h2 := h0a a ha _ hb1
  rw [← map_smul] at h2
  obtain ⟨x0, hx0⟩ := (hex a ha).2 0 _ h2
  have := P.iso0
  have := P.iso1
  obtain ⟨x, rfl⟩ := map_iso_surj F (P.a 0) x0
  have hfx : (F.map P.f).hom x = a • a • b := by
    apply map_iso_inj F (P.ι 1 0)
    rw [← ModuleCat.comp_apply, ← F.map_comp, P.w, ← P.aδ 0 0, F.map_comp, ModuleCat.comp_apply, ← cechDifferential_zero, hx0,
      map_smul, map_smul]
  refine ⟨x, ?_⟩
  funext s
  rw [cmk _ s]
  obtain ⟨y, hy⟩ := hsurj (s.obj 0).1 (s.obj 0).2
  change (F.map (s.obj 0).2).hom x = a ^ 3 • c (ComposableArrows.mk₀ ((pts j A).elementsMk (s.obj 0).1 (s.obj 0).2))
  rw [← c_eq j F c _ hy, ← hy, F.map_comp, ModuleCat.comp_apply, hfx, map_smul, map_smul, key, smul_smul, smul_smul,
    pow_three, mul_assoc]
end CrystallineSemistableComparison.Auxfi

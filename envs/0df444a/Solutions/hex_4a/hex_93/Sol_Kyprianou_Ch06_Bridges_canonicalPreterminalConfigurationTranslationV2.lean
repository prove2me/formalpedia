-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.canonicalPreterminalConfigurationTranslationV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:34:12.858131+00:00
-- url     : https://prove2.me/submissions/6fa97dff-aa38-4500-bc2f-4126cb589453

import Mathlib
import Theorems.hex_d8.hex_a6.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionDataTranslationAtContactV2
import Theorems.hex_01.hex_d5.Thm_Kyprianou_Ch06_Bridges_totalLocalTimeTranslationAtAttainedLevelV2
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The entire preterminal excursion configuration after an attained contact
is the shifted configuration of the restarted path and clock. -/
theorem solution {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (w : Omega) (T s : NNReal)
    (hm : Monotone (fun t => L t w))
    (hT : L T w = s)
    (hB : ∀ t : NNReal, BddAbove ((fun r => X r w) '' Icc 0 t))
    (hX : X T w = runningMaximum X T w) :
    let Y := fun r z => X (T+r) z-X T z
    let K := fun r z => L (T+r) z-L T z
    (preterminalExcursionConfigurationV2 X L w).restrict {z | s < z.1} =
      (preterminalExcursionConfigurationV2 Y K w).map
        (fun z : NNReal × ExcursionMarkV2 => (s+z.1,z.2)) := by
  classical
  dsimp only
  let Y (r : NNReal) (z : Omega) := X (T+r) z-X T z
  let K (r : NNReal) (z : Omega) := L (T+r) z-L T z
  let U := totalLocalTimeV2 L w
  let V := totalLocalTimeV2 K w
  have hUV : U = (s:WithTop NNReal)+V :=
    Bridges.totalLocalTimeTranslationAtAttainedLevelV2 L w T s hm hT
  have hmark (u : NNReal) (hu : 0 < u) :
      indexedExcursionV2 X L (s+u) w = indexedExcursionV2 Y K u w := by
    unfold indexedExcursionV2
    rw [Bridges.canonicalExcursionDataTranslationAtContactV2 X L w T s u hm hT hu hB hX]
  let E := NNReal × ExcursionMarkV2
  let A : Set E := {z | 0 < z.1 ∧ (z.1:WithTop NNReal) < U ∧
      indexedExcursionV2 X L z.1 w = some z.2}
  let B : Set E := {z | 0 < z.1 ∧ (z.1:WithTop NNReal) < V ∧
      indexedExcursionV2 Y K z.1 w = some z.2}
  let C : Set A := {z | s < z.val.1}
  let f : E → E := fun z => (s+z.1,z.2)
  have hf : Measurable f := by
    exact (measurable_const.add measurable_fst).prodMk measurable_snd
  have hto (z : B) : f z.val ∈ A := by
    refine ⟨lt_of_lt_of_le z.property.1 (by change z.val.1 ≤ s+z.val.1; rw [add_comm]; exact le_self_add),?_,?_⟩
    · change ((s+z.val.1:NNReal):WithTop NNReal) < U
      rw [WithTop.coe_add,hUV,WithTop.add_lt_add_iff_left WithTop.coe_ne_top]
      exact z.property.2.1
    · change indexedExcursionV2 X L (s+z.val.1) w = some z.val.2
      rw [hmark _ z.property.1]
      exact z.property.2.2
  let forward (z : B) : C := ⟨⟨f z.val,hto z⟩,lt_add_of_pos_right _ z.property.1⟩
  let g (z : C) : E := (z.val.val.1-s,z.val.val.2)
  have hg (z : C) : g z ∈ B := by
    have hs : s < z.val.val.1 := z.property
    have hu : 0 < z.val.val.1-s := tsub_pos_of_lt hs
    have he : s+(z.val.val.1-s) = z.val.val.1 := by
      rw [add_comm,tsub_add_cancel_of_le hs.le]
    refine ⟨hu,?_,?_⟩
    · change ((z.val.val.1-s:NNReal):WithTop NNReal) < V
      apply (WithTop.add_lt_add_iff_left (x:=(s:WithTop NNReal)) WithTop.coe_ne_top).mp
      rw [← WithTop.coe_add,he,← hUV]
      exact z.val.property.2.1
    · change indexedExcursionV2 Y K (z.val.val.1-s) w = some z.val.val.2
      rw [← hmark _ hu,he]
      exact z.val.property.2.2
  let backward (z : C) : B := ⟨g z,hg z⟩
  let e : B ≃ C :=
    { toFun := forward, invFun := backward
      left_inv := by
        intro z
        apply Subtype.ext
        apply Prod.ext
        · change s+z.val.1-s = z.val.1
          rw [add_comm,add_tsub_cancel_right]
        · rfl
      right_inv := by
        intro z
        apply Subtype.ext
        apply Subtype.ext
        apply Prod.ext
        · change s+(z.val.val.1-s) = z.val.val.1
          rw [add_comm,tsub_add_cancel_of_le z.property.le]
        · rfl }
  have hR : MeasurableSet {z : E | s < z.1} :=
    measurableSet_lt measurable_const measurable_fst
  ext D hD
  change (Measure.sum (fun a : A => Measure.dirac a.val)).restrict {z : E | s < z.1} D =
    ((Measure.sum (fun b : B => Measure.dirac b.val)).map f) D
  rw [Measure.restrict_apply hD,Measure.map_apply hf hD,Measure.sum_apply _ (hD.inter hR),
    Measure.sum_apply _ (hf hD)]
  let H (a : A) := Measure.dirac a.val D
  have hcount (a : A) : Measure.dirac a.val (D ∩ {z : E | s < z.1}) =
      C.indicator H a := by
    rw [Measure.dirac_apply' _ (hD.inter hR)]
    by_cases ha : a ∈ C
    · rw [indicator_of_mem ha]
      dsimp [H]
      rw [Measure.dirac_apply' _ hD]
      by_cases hd : a.val ∈ D
      · have hh : a.val ∈ D ∩ {z : E | s < z.1} := ⟨hd,ha⟩
        rw [indicator_of_mem hh,indicator_of_mem hd]
      · rw [indicator_of_notMem (fun h => hd h.1),indicator_of_notMem hd]
    · rw [indicator_of_notMem ha]
      rw [indicator_of_notMem (fun h => ha h.2)]
  simp_rw [hcount,← tsum_subtype C H]
  rw [← e.tsum_eq]
  apply tsum_congr
  intro b
  dsimp [H,e,forward]
  rw [Measure.dirac_apply' _ hD,Measure.dirac_apply' _ (hf hD)]
  rfl

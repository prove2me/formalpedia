-- Prove2me | solution 1 for actualClockRecordGrowthAndAttainedOrCofinalPrecontactV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T00:52:06.458537+00:00
-- url     : https://prove2.me/submissions/b643f797-4cf4-4645-b1f2-c950d048bf7d

import Mathlib.Topology.Instances.NNReal.Lemmas
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Data.Finset.Max
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Theorems.hex_e6.hex_54.Thm_strictClockPrelevelDetectsOpenMaximumContactsV1
import Theorems.hex_e7.hex_47.Thm_locallyFinitePositiveMaximumContactsHavePositiveClockAtomsV1

open Set Filter Kyprianou.Ch06
open scoped NNReal Topology
set_option autoImplicit false
open Set Filter MeasureTheory Kyprianou.Ch06
open scoped ENNReal NNReal Topology

private theorem regularClockGeometryFromPostRecordContactsV1
    {Ω : Type} (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal) (w : Ω)
    (hX0 : X 0 w = runningMaximum X 0 w)
    (hM : Monotone (fun u => L u w))
    (hPre : ∀ (t : NNReal), 0 < t → let s := sSup ((fun u => L u w) '' Iio t)
      s ≤ L t w ∧ ∀ a < t, L a w < s ↔
        ∃ u : NNReal, a < u ∧ u < t ∧ X u w = runningMaximum X u w)
    (hFuture : ∀ (t : NNReal), 0 < t → ∀ x : ℝ,
      (∀ r < t, runningMaximum X r w ≤ x) → x < runningMaximum X t w →
      ∀ u > t, ∃ a : NNReal, t < a ∧ a < u ∧ X a w = runningMaximum X a w) :
    (∀ (t : NNReal), 0 < t → ∀ x : ℝ,
      (∀ r < t, runningMaximum X r w ≤ x) → x < runningMaximum X t w →
      ∀ u > t, sSup ((fun a => L a w) '' Iio t) < L u w) ∧
    (∀ (t : NNReal), 0 < t →
      let g := sSup {u : NNReal | u < t ∧ X u w = runningMaximum X u w}
      g < t → 0 < g → ∀ b : ℝ, b < runningMaximum X g w →
        ∃ a < g, b < runningMaximum X a w) := by
  constructor
  · intro t ht x hx hxt u hu
    obtain ⟨a,hta,hau,hC⟩ := hFuture t ht x hx hxt u hu
    have h₁ := (hPre t ht).1
    have h₂ := (hPre u (ht.trans hu))
    have h₃ := (h₂.2 t hu).mpr ⟨a,hta,hau,hC⟩
    exact (h₁.trans_lt h₃).trans_le h₂.1
  · intro t ht
    let C : Set NNReal := {u : NNReal | u < t ∧ X u w = runningMaximum X u w}
    let g := sSup C
    change g < t → 0 < g → ∀ b : ℝ, b < runningMaximum X g w →
        ∃ a < g, b < runningMaximum X a w
    intro hgt hg b hb
    by_contra! hbad
    obtain ⟨a,hga,hat,haC⟩ := hFuture g hg b hbad hb t hgt
    have hC : BddAbove C := ⟨t,fun u hu => hu.1.le⟩
    exact hga.not_ge (le_csSup hC ⟨hat,haC⟩)

private theorem earlierLabelSamplesLastPositiveFiniteMaximumContactV1
    {Ω : Type} (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal) (w : Ω)
    (t : NNReal) (ht : 0 < t) (hX0 : X 0 w = runningMaximum X 0 w)
    (hm : Monotone (fun u => L u w))
    (hF : {u : NNReal | 0 < u ∧ u ≤ t ∧ X u w = runningMaximum X u w}.Finite)
    (hAtom : ∀ u : NNReal, 0 < u → X u w = runningMaximum X u w →
      sSup ((fun a => L a w) '' Iio u) < L u w) :
    let g := sSup {u : NNReal | u < t ∧ X u w = runningMaximum X u w}
    let s := sSup ((fun a => L a w) '' Iio t)
    g < t ∧ (0 < g → ∃ r < s, inverseLocalTime L r w = (g:WithTop NNReal)) := by
  classical
  dsimp only
  let C : Set NNReal := {u : NNReal | u < t ∧ X u w = runningMaximum X u w}
  let g := sSup C
  let s := sSup ((fun a => L a w) '' Iio t)
  have hFC : C.Finite := (hF.insert (0:NNReal)).subset (by
    intro u hu
    by_cases hu0 : u = 0
    · exact Or.inl hu0
    · exact Or.inr ⟨pos_of_ne_zero hu0,hu.1.le,hu.2⟩)
  have hC : C.Nonempty := ⟨0,ht,hX0⟩
  have hb : BddAbove C := ⟨t,fun u hu => hu.1.le⟩
  let F := hFC.toFinset
  have hF' : F.Nonempty := by
    obtain ⟨u,hu⟩ := hC
    exact ⟨u,hFC.mem_toFinset.mpr hu⟩
  let u := F.max' hF'
  have hu : u ∈ C := hFC.mem_toFinset.mp (Finset.max'_mem F hF')
  have huG : u = g := by
    apply le_antisymm (le_csSup hb hu)
    exact csSup_le hC fun r hr => Finset.le_max' F _ (hFC.mem_toFinset.mpr hr)
  have hg : g ∈ C := huG ▸ hu
  refine ⟨hg.1,?_⟩
  intro hg0
  let r := sSup ((fun a => L a w) '' Iio g)
  have hAtom' : r < L g w := hAtom g hg0 hg.2
  have hLg : L g w ≤ s := le_csSup
    ⟨L t w,by rintro _ ⟨u,hu,rfl⟩; exact hm hu.le⟩ ⟨g,hg.1,rfl⟩
  refine ⟨r,hAtom'.trans_le hLg,?_⟩
  apply le_antisymm
  · exact sInf_le ⟨g,hAtom',rfl⟩
  · apply le_sInf
    rintro _ ⟨a,ha,rfl⟩
    apply WithTop.coe_le_coe.mpr
    by_contra! h
    have hr : L a w ≤ r := le_csSup
      ⟨L g w,by rintro _ ⟨j,hj,rfl⟩; exact hm hj.le⟩ ⟨a,h,rfl⟩
    exact ha.not_ge hr

theorem solution
    {Ω : Type} (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal) (w : Ω)
    (hB : ∀ t : NNReal, BddAbove ((fun u => X u w) '' Icc 0 t))
    (hm : Monotone (fun u => L u w))
    (hSupp : HasLocalTimeSupportAtMaximum X L w)
    (hBranch :
      (∀ (t : NNReal), 0 < t → ∀ x : ℝ,
        (∀ r < t, runningMaximum X r w ≤ x) → x < runningMaximum X t w →
        ∀ u > t, ∃ v : NNReal, t < v ∧ v < u ∧ X v w = runningMaximum X v w) ∨
      (∀ t : NNReal, {u : NNReal | 0 < u ∧ u ≤ t ∧ X u w = runningMaximum X u w}.Finite)) :
    (∀ (t : NNReal), 0 < t → ∀ x : ℝ,
      (∀ r < t, runningMaximum X r w ≤ x) → x < X t w →
      ∀ u > t, sSup ((fun a => L a w) '' Iio t) < L u w) ∧
    (∀ (t : NNReal), 0 < t →
      let g := sSup {u : NNReal | u < t ∧ X u w = runningMaximum X u w}
      let s := sSup ((fun a => L a w) '' Iio t)
      g < t → 0 < g →
        (∃ r < s, inverseLocalTime L r w = (g:WithTop NNReal)) ∨
        (∀ b : ℝ, b < runningMaximum X g w →
          ∃ a < g, b < runningMaximum X a w)) := by
  have h0 : X 0 w = runningMaximum X 0 w := by simp [runningMaximum]
  have hXM (t : NNReal) : X t w ≤ runningMaximum X t w :=
    le_csSup (hB t) ⟨t,⟨zero_le,le_rfl⟩,rfl⟩
  rcases hBranch with hRegular|hFinite
  · have h := regularClockGeometryFromPostRecordContactsV1 X L w h0 hm
      (fun t ht => strictClockPrelevelDetectsOpenMaximumContactsV1 X L w t ht hm hSupp)
      hRegular
    exact ⟨fun t ht x hxt htX => h.1 t ht x hxt (htX.trans_le (hXM t)),
      fun t ht hgt hg => .inr (h.2 t ht hgt hg)⟩
  · have hAtom := locallyFinitePositiveMaximumContactsHavePositiveClockAtomsV1 X L w hm hSupp hFinite
    constructor
    · intro t ht x hx hXt u hu
      have hContact : X t w = runningMaximum X t w := by
        apply le_antisymm (hXM t)
        change sSup ((fun r => X r w) '' Icc 0 t) ≤ X t w
        have hN : ((fun r => X r w) '' Icc 0 t).Nonempty := ⟨X t w,t,⟨zero_le,le_rfl⟩,rfl⟩
        apply csSup_le hN
        rintro _ ⟨r,hr,rfl⟩
        rcases hr.2.lt_or_eq with hlt|he
        · exact ((hXM r).trans (hx r hlt)).trans hXt.le
        · rw [he]
      exact (hAtom t ht hContact).trans_le (hm hu.le)
    · intro t ht
      dsimp only
      intro _ hg
      exact .inl ((earlierLabelSamplesLastPositiveFiniteMaximumContactV1
        X L w t ht h0 hm (hFinite t) hAtom).2 hg)

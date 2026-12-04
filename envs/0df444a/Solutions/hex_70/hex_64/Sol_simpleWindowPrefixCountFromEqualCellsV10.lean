-- Prove2me | solution 1 for simpleWindowPrefixCountFromEqualCellsV10
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T11:22:15.655646+00:00
-- url     : https://prove2.me/submissions/3461acca-0d21-4e5a-bf3c-229d9a381a77

import Theorems.hex_b6.hex_bb.Thm_finiteGridPrefixSelectionEventuallyExactV9
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Theorems.hex_0f.hex_98.Thm_simplePointSetEventuallySeparatedByMeshV9
open Set
open scoped NNReal
set_option autoImplicit false

private theorem equalLocalTimeMeshPartitionV9 (H : NNReal) (n : Nat) :
    let d := H/((n:NNReal)+1)
    let cell (i : Fin (n+1)) := Ioc ((i.val:NNReal)*d) (((i.val+1:Nat):NNReal)*d)
    (⋃ i, cell i) = Ioc 0 H ∧
    Pairwise (fun i j => Disjoint (cell i) (cell j)) ∧
    (∀ i x y, x ∈ cell i → y ∈ cell i → dist x y ≤ (d : ℝ)) := by
  dsimp only
  let d := H/((n:NNReal)+1)
  let C (i : Nat) := Ioc ((i:NNReal)*d) (((i+1:Nat):NNReal)*d)
  have hMono (i j : Nat) (hij : i ≤ j) :
      (i:NNReal)*d ≤ (j:NNReal)*d :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (by positivity)
  have hUnion (k : Nat) : (⋃ i : Fin k, C i.val) = Ioc 0 ((k:NNReal)*d) := by
    induction k with
    | zero => simp [C]
    | succ k ih =>
      have he : (⋃ i : Fin (k+1), C i.val) = (⋃ i : Fin k, C i.val) ∪ C k := by
        ext x
        simp only [Set.mem_iUnion,Set.mem_union]
        constructor
        · rintro ⟨i,hi⟩
          by_cases hik : i.val < k
          · exact Or.inl ⟨⟨i.val,hik⟩,hi⟩
          · exact Or.inr ((show i.val = k by omega) ▸ hi)
        · rintro (⟨i,hi⟩|hi)
          · exact ⟨⟨i.val,i.isLt.trans (Nat.lt_succ_self _)⟩,hi⟩
          · exact ⟨⟨k,Nat.lt_succ_self _⟩,hi⟩
      rw [he,ih]
      exact Ioc_union_Ioc_eq_Ioc (by positivity) (hMono k (k+1) (Nat.le_succ _))
  have hEnd : (((n+1:Nat):NNReal)*d) = H := by
    rw [show d = H/((n:NNReal)+1) from rfl,Nat.cast_add,Nat.cast_one,mul_comm]
    exact div_mul_cancel₀ _ (by positivity)
  have hd (i j : Nat) (hij : i < j) : Disjoint (C i) (C j) := by
    rw [Set.disjoint_left]
    rintro x ⟨_,hxi⟩ ⟨hxj,_⟩
    exact (not_lt_of_ge (hxi.trans (hMono _ _ (Nat.succ_le_of_lt hij)))) hxj
  refine ⟨(hUnion _).trans (by rw [hEnd]),?_,?_⟩
  · intro i j hij
    have hi : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hi with h|h
    · exact hd _ _ h
    · exact (hd _ _ h).symm
  · intro i x y hx hy
    change x ∈ C i.val at hx
    change y ∈ C i.val at hy
    have bound (a b : NNReal) (ha : a ∈ C i.val) (hb : b ∈ C i.val) : (a:ℝ) - b ≤ (d:ℝ) := by
      have h1 : (a:ℝ) ≤ ((i.val:ℝ)+1)*(d:ℝ) := by exact_mod_cast ha.2
      have h2 : (i.val:ℝ)*(d:ℝ) ≤ (b:ℝ) := by exact_mod_cast hb.1.le
      linarith
    rw [NNReal.dist_eq,abs_le]
    exact ⟨by linarith [bound y x hy hx],bound x y hx hy⟩
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem pointSumCountEqualsFiniteIntersectionCardV9
    {E : Type} [MeasurableSpace E] (A S : Set E) (hS : MeasurableSet S)
    (hFin : (A ∩ S).Finite) :
    (Measure.sum (fun a : A => Measure.dirac a.val)) S = (hFin.toFinset.card : ENNReal) := by
  classical
  rw [Measure.sum_apply _ hS]
  have hD (a : A) : Measure.dirac a.val S =
      {a : A | a.val ∈ S}.indicator (fun _ => (1 : ENNReal)) a := by
    rw [Measure.dirac_apply' _ hS]
    by_cases hk : a.val ∈ S <;> simp [hk]
  simp_rw [hD]
  rw [← tsum_subtype]
  let e : {a : A // a.val ∈ S} ≃ ↑(A ∩ S) := {
    toFun a := ⟨a.val.val,a.val.property,a.property⟩
    invFun a := ⟨⟨a.val,a.property.1⟩,a.property.2⟩
    left_inv a := rfl
    right_inv a := rfl }
  calc
    (∑' (_ : {a : A // a.val ∈ S}), (1 : ENNReal)) =
        ∑' (_ : ↑(A ∩ S)), (1 : ENNReal) := e.tsum_eq (fun _ : ↑(A ∩ S) => (1 : ENNReal))
    _ = ∑' (_ : ↥hFin.toFinset), (1 : ENNReal) := by
      have he : (↑(hFin.toFinset) : Set E) = A ∩ S := hFin.coe_toFinset
      exact congrArg (fun T : Set E => ∑' (_ : T), (1 : ENNReal)) he.symm
    _ = _ := by
      have h := Finset.tsum_subtype hFin.toFinset (fun _ : E => (1 : ENNReal))
      simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using h
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

private theorem meshOccupiedCellCountsAreBelowAndEventuallyEqualPointCardV9
    {E T : Type} [MetricSpace T] (A : Finset E) (label : E → T)
    (hInj : Set.InjOn label (A : Set E))
    (cell : (n : Nat) → T → Fin (n+1)) (δ : Nat → ℝ)
    (hδ : Tendsto δ atTop (nhds 0))
    (hDiam : ∀ n (a : E), a ∈ A → ∀ (b : E), b ∈ A → cell n (label a) = cell n (label b) → dist (label a) (label b) ≤ δ n) :
    let occupied (n : Nat) (j : Fin (n+1)) := ∃ a ∈ A, cell n (label a) = j
    let S (n : Nat) : ENNReal := ∑ j : Fin (n+1), if occupied n j then 1 else 0
    (∀ n, S n ≤ (A.card : ENNReal)) ∧
    (∀ᶠ n in atTop, S n = (A.card : ENNReal)) := by
  classical
  let J (n : Nat) := A.image (fun a => cell n (label a))
  have ht (n : Nat) : (∑ j : Fin (n+1),
      if ∃ a ∈ A, cell n (label a) = j then (1 : ENNReal) else 0) = (J n).card := by
    rw [show (↑((J n).card) : ENNReal) = ∑ j ∈ J n, (1 : ENNReal) by
      simp [nsmul_eq_mul]]
    rw [← Finset.sum_filter]
    have he : Finset.univ.filter (fun j : Fin (n+1) => ∃ a ∈ A, cell n (label a) = j) = J n := by
      ext j
      simp [J]
    rw [he]
  have pair (a : E) (ha : a ∈ A) (b : E) (hb : b ∈ A) :
      ∀ᶠ n in atTop, cell n (label a) = cell n (label b) → a = b := by
    by_cases hab : a = b
    · exact Filter.Eventually.of_forall (fun _ _ => hab)
    · have hne : label a ≠ label b := fun h => hab (hInj ha hb h)
      have hpos : 0 < dist (label a) (label b) := dist_pos.mpr hne
      have hn : ∀ᶠ n in atTop, δ n < dist (label a) (label b) :=
        hδ.eventually (Iio_mem_nhds hpos)
      filter_upwards [hn] with n hsmall he
      exact False.elim (hsmall.not_ge (hDiam n a ha b hb he))
  have hInner (a : E) (ha : a ∈ A) : ∀ᶠ n in atTop, ∀ b ∈ A,
      cell n (label a) = cell n (label b) → a = b := (Filter.eventually_all_finset A).mpr (pair a ha)
  have hEventually : ∀ᶠ n in atTop, ∀ a ∈ A, ∀ b ∈ A,
      cell n (label a) = cell n (label b) → a = b :=
    (Filter.eventually_all_finset A).mpr hInner
  dsimp only
  refine ⟨fun n => ?_,?_⟩
  · rw [ht]
    exact Nat.cast_le.mpr Finset.card_image_le
  · filter_upwards [hEventually] with n hn
    rw [ht]
    have hIn : Set.InjOn (fun a => cell n (label a)) (A : Set E) :=
      fun a ha b hb hh => hn a ha b hb hh
    exact congrArg (Nat.cast : Nat → ENNReal) (Finset.card_image_iff.mpr hIn)
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {E : Type} [MeasurableSpace E]
    (A : Set (NNReal × E)) (hDistinct : Set.InjOn Prod.fst A)
    (B : Set E) (hB : MeasurableSet B) (H : NNReal)
    (hFin : (A ∩ (Ioc 0 H ×ˢ B)).Finite) (t : NNReal) (ht : t ≤ H) :
    let μ := Measure.sum (fun a : A => Measure.dirac a.val)
    let d (n : Nat) := H/((n:NNReal)+1)
    let cell (n : Nat) (i : Fin (n+1)) :=
      Ioc ((i.val:NNReal)*d n) (((i.val+1:Nat):NNReal)*d n)
    ∀ᶠ n in atTop, (∑ i : Fin (n+1),
      if (i.val:NNReal)*d n < t ∧ μ (cell n i ×ˢ B) ≠ 0 then (1 : ENNReal) else 0) =
        μ (Ioc 0 t ×ˢ B) := by
  classical
  let F := hFin.toFinset
  let μ := Measure.sum (fun a : A => Measure.dirac a.val)
  let d (n : Nat) := H/((n:NNReal)+1)
  let cell (n : Nat) (i : Fin (n+1)) :=
    Ioc ((i.val:NNReal)*d n) (((i.val+1:Nat):NNReal)*d n)
  have hMesh (n : Nat) := equalLocalTimeMeshPartitionV9 H n
  have hIn (n : Nat) (a : NNReal) (ha : a ∈ Ioc 0 H) : ∃ i, a ∈ cell n i := by
    have h : a ∈ ⋃ i, cell n i := by rw [(hMesh n).1]; exact ha
    exact Set.mem_iUnion.mp h
  let idx (n : Nat) (a : NNReal) : Fin (n+1) :=
    if ha : a ∈ Ioc 0 H then Classical.choose (hIn n a ha) else ⟨0,Nat.succ_pos _⟩
  have hf (n : Nat) (a : NNReal) (ha : a ∈ Ioc 0 H) : a ∈ cell n (idx n a) := by
    simp only [idx,dif_pos ha]
    exact Classical.choose_spec (hIn n a ha)
  have hCellSub (n : Nat) (i : Fin (n+1)) : cell n i ⊆ Ioc 0 H := by
    intro a ha
    have h : a ∈ ⋃ i, cell n i := Set.mem_iUnion.mpr ⟨i,ha⟩
    rwa [(hMesh n).1] at h
  have he (n : Nat) (a : NNReal) (ha : a ∈ Ioc 0 H) (i : Fin (n+1)) :
      a ∈ cell n i ↔ idx n a = i := by
    constructor
    · intro hi
      by_contra hn
      exact Set.disjoint_left.mp ((hMesh n).2.1 hn) (hf n a ha) hi
    · intro hi
      exact hi ▸ hf n a ha
  have hMeas (n : Nat) (i : Fin (n+1)) : MeasurableSet (cell n i ×ˢ B) :=
    measurableSet_Ioc.prod hB
  have hSub (n : Nat) (i : Fin (n+1)) :
      A ∩ (cell n i ×ˢ B) ⊆ A ∩ (Ioc 0 H ×ˢ B) :=
    fun a ha => ⟨ha.1,hCellSub n i ha.2.1,ha.2.2⟩
  have hOcc (n : Nat) (i : Fin (n+1)) : μ (cell n i ×ˢ B) ≠ 0 ↔
      ∃ a ∈ F, idx n a.1 = i := by
    let G := hFin.subset (hSub n i)
    rw [show μ (cell n i ×ˢ B) = (G.toFinset.card : ENNReal) from
      pointSumCountEqualsFiniteIntersectionCardV9 A _ (hMeas n i) G]
    constructor
    · intro h
      have hn : G.toFinset.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero (by simpa using h))
      obtain ⟨a,ha⟩ := hn
      have hga := G.mem_toFinset.mp ha
      have hfa := hSub n i hga
      exact ⟨a,hFin.mem_toFinset.mpr hfa,(he n a.1 hfa.2.1 i).mp hga.2.1⟩
    · rintro ⟨a,ha,hi⟩
      have hfa := hFin.mem_toFinset.mp ha
      have hg : a ∈ G.toFinset := G.mem_toFinset.mpr ⟨hfa.1,(he n a.1 hfa.2.1 i).mpr hi,hfa.2.2⟩
      exact_mod_cast (Finset.card_pos.mpr ⟨a,hg⟩).ne'
  have hInjective : Set.InjOn Prod.fst (F : Set (NNReal × E)) :=
    fun a ha b hb h => hDistinct (hFin.mem_toFinset.mp ha).1 (hFin.mem_toFinset.mp hb).1 h
  have hDiam (n : Nat) (a : NNReal × E) (ha : a ∈ F) (b : NNReal × E) (hb : b ∈ F)
      (h : idx n a.1 = idx n b.1) : dist a.1 b.1 ≤ (d n : ℝ) := by
    apply (hMesh n).2.2 (idx n a.1)
    · exact hf n a.1 (hFin.mem_toFinset.mp ha).2.1
    · rw [h]
      exact hf n b.1 (hFin.mem_toFinset.mp hb).2.1
  have hDelta : Tendsto (fun n => (d n : ℝ)) atTop (nhds 0) := by
    have ht : Tendsto (fun n : Nat => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have hi : Tendsto (fun n : Nat => ((n:ℝ)+1)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp ht
    simpa only [d,NNReal.coe_div,NNReal.coe_mul,NNReal.coe_inv,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one,div_eq_mul_inv,mul_zero]
      using (tendsto_const_nhds (x := (H:ℝ))).mul hi
  let Fsub := F.filter (fun a => a.1 ≤ t)
  have hFs (a : NNReal × E) (ha : a ∈ Fsub) : a ∈ F := (Finset.mem_filter.mp ha).1
  have h := (meshOccupiedCellCountsAreBelowAndEventuallyEqualPointCardV9 Fsub Prod.fst
    (fun a ha b hb he => hInjective (hFs a ha) (hFs b hb) he) idx
    (fun n => (d n : ℝ)) hDelta
    (fun n a ha b hb he => hDiam n a (hFs a ha) b (hFs b hb) he)).2
  let lower (n : Nat) (a : NNReal × E) := ((idx n a.1).val:NNReal)*d n
  have hC (n : Nat) (a : NNReal × E) (ha : a ∈ F) :
      lower n a < a.1 ∧ a.1 ≤ lower n a + d n := by
    have hx := hf n a.1 (hFin.mem_toFinset.mp ha).2.1
    refine ⟨hx.1,?_⟩
    simpa only [lower,Nat.cast_add,Nat.cast_one,add_mul,one_mul] using hx.2
  have hDelta' : Tendsto d atTop (nhds 0) := by
    exact NNReal.tendsto_coe.mp hDelta
  have hpre := finiteGridPrefixSelectionEventuallyExactV9 F Prod.fst lower d hDelta' hC t
  have hSubset : A ∩ (Ioc 0 t ×ˢ B) ⊆ A ∩ (Ioc 0 H ×ˢ B) :=
    fun a ha => ⟨ha.1,⟨ha.2.1.1,ha.2.1.2.trans ht⟩,ha.2.2⟩
  let hk := hFin.subset hSubset
  have heq : Fsub = hk.toFinset := by
    ext a
    constructor
    · intro h
      obtain ⟨hf,ht'⟩ := Finset.mem_filter.mp h
      have hp := hFin.mem_toFinset.mp hf
      exact hk.mem_toFinset.mpr ⟨hp.1,⟨hp.2.1.1,ht'⟩,hp.2.2⟩
    · intro h
      have hp := hk.mem_toFinset.mp h
      exact Finset.mem_filter.mpr ⟨hFin.mem_toFinset.mpr (hSubset hp),hp.2.1.2⟩
  have hfull : μ (Ioc 0 t ×ˢ B) = (Fsub.card : ENNReal) := by
    rw [heq]
    exact pointSumCountEqualsFiniteIntersectionCardV9 A _ (measurableSet_Ioc.prod hB) hk
  dsimp only
  filter_upwards [h,hpre] with n hn hp
  change (∑ i : Fin (n+1), if (i.val:NNReal)*d n < t ∧ μ (cell n i ×ˢ B) ≠ 0
    then (1 : ENNReal) else 0) = μ (Ioc 0 t ×ˢ B)
  rw [hfull,← hn]
  apply Finset.sum_congr rfl
  intro i _
  have hi : (i.val:NNReal)*d n < t ∧ μ (cell n i ×ˢ B) ≠ 0 ↔
      ∃ a ∈ Fsub, idx n a.1 = i := by
    rw [hOcc]
    constructor
    · rintro ⟨hlt,a,ha,rfl⟩
      exact ⟨a,Finset.mem_filter.mpr ⟨ha,(hp a ha).mp hlt⟩,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨hf,ht'⟩ := Finset.mem_filter.mp ha
      exact ⟨(hp a hf).mpr ht',a,hf,rfl⟩
  simp only [hi]

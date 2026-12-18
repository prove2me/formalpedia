-- Prove2me | solution 1 for MindUploadOpen.AlexanderUnion.dual_collapsible
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-18T08:15:27.455169+00:00
-- url     : https://prove2.me/submissions/e3b1bdf7-4655-45ff-9796-7723ccc9a3f2

import Definitions.hex_b9.hex_4e.Def_MOP_AlexanderUnion
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Preorder.Finite
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Logic.Relation

open Set

open Set
open scoped BigOperators

namespace LocalHalfspaceSweep

/-- A zero-column-sum matrix whose off-diagonal entries are nonnegative has
zero in the convex hull of its columns. This is the finite certificate used
in the local halfspace sweep; the diagonal is unrestricted. -/
theorem zero_mem_convexHull_of_offDiag_nonneg
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (c : ι → ι → ℝ)
    (hsum : ∀ j, ∑ i, c j i = 0)
    (hoff : ∀ i j, i ≠ j → 0 ≤ c j i) :
    (0 : ι → ℝ) ∈ convexHull ℝ (range c) := by
  classical
  let S := convexHull ℝ (range c)
  have hcompact : IsCompact S := (finite_range c).isCompact_convexHull ℝ
  by_contra h
  obtain ⟨f, u, hu, hf⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ (range c)) hcompact.isClosed h
  have hu0 : 0 < u := by simpa using hu
  let a : ι → ℝ := fun i => f (Pi.single i 1)
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  have hmax : ∀ i, a i ≤ a j := fun i => hj i (Finset.mem_univ i)
  have hdecomp (v : ι → ℝ) : (∑ i, v i • Pi.single i (1 : ℝ)) = v := by
    simpa only [← Pi.single_smul', smul_eq_mul, mul_one] using (Finset.univ_sum_single v)
  have hformula (v : ι → ℝ) : f v = ∑ i, a i * v i := by
    calc
      f v = f (∑ i, v i • Pi.single i (1 : ℝ)) := congrArg f (hdecomp v).symm
      _ = ∑ i, a i * v i := by
        simp only [map_sum, map_smul, smul_eq_mul]
        exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hbound : (∑ i, (a i - a j) * c j i) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    by_cases hij : i = j
    · simp [hij]
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax i)) (hoff i j hij)
  have heq : (∑ i, (a i - a j) * c j i) = f (c j) := by
    rw [hformula]
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_zero, sub_zero]
  have hpos : 0 < f (c j) := hu0.trans
    (hf (c j) (subset_convexHull ℝ (range c) ⟨j, rfl⟩))
  rw [heq] at hbound
  exact hpos.not_ge hbound

/-- Local obstruction to deleting a single face during a sweep.
The common closure point has been translated to zero. -/
theorem no_single_face_cut
    {ι E : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (A : ι → Set E) (x : ι → E)
    (hK : Convex ℝ K) (hopen : ∀ i, IsOpen (A i)) (hcv : ∀ i, Convex ℝ (A i))
    (hzero : ∀ i, (0 : E) ∈ closure (A i))
    (hxK : ∀ i, x i ∈ K) (hx : ∀ i j, i ≠ j → x j ∈ A i)
    (hcover : ∀ y ∈ K, ∃ i, y ∈ A i)
    (hempty : ¬ ∃ y : E, ∀ i, y ∈ A i) : False := by
  classical
  let P : Set (ι → E) := Set.pi Set.univ A
  let D : E →ₗ[ℝ] (ι → E) :=
    { toFun := fun y _ => y
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hcP : Convex ℝ P := convex_pi fun i _ => hcv i
  have hoP : IsOpen P := isOpen_set_pi finite_univ fun i _ => hopen i
  have hd : Disjoint P (LinearMap.range D : Set (ι → E)) := by
    rw [Set.disjoint_left]
    rintro z hz ⟨y, rfl⟩
    exact hempty ⟨y, fun i => hz i trivial⟩
  obtain ⟨F, u, hF, hD⟩ := geometric_hahn_banach_open hcP hoP D.range.convex hd
  have hD0 (y : E) : F (D y) = 0 := by
    by_contra hn
    have h := hD (D (((u - 1) / F (D y)) • y)) ⟨_, rfl⟩
    rw [map_smul, map_smul, smul_eq_mul, div_mul_cancel₀ _ hn] at h
    linarith
  have hu : u ≤ 0 := by simpa using hD 0 ⟨0, by simp⟩
  have hneg (z : ι → E) (hz : z ∈ P) : F z < 0 := (hF z hz).trans_le hu
  have hcl (z : ι → E) (hz : z ∈ closure P) : F z ≤ 0 := by
    exact (closure_minimal (fun y hy => (hneg y hy).le)
      (isClosed_le F.continuous continuous_const) hz : F z ≤ 0)
  let L : ι → E →L[ℝ] ℝ := fun i => -(F.comp (ContinuousLinearMap.single ℝ (fun _ : ι => E) i))
  have hnonneg (i : ι) (y : E) (hy : y ∈ A i) : 0 ≤ L i y := by
    have hp : Pi.single i y ∈ closure P := by
      change Pi.single i y ∈ closure (Set.pi Set.univ A)
      rw [closure_pi_set]
      intro j hj
      by_cases hji : j = i
      · subst j
        simpa using (subset_closure hy : y ∈ closure (A i))
      · simpa [Pi.single_eq_of_ne hji] using hzero j
    simpa [L] using hcl (Pi.single i y) hp
  have hLne (i : ι) : L i ≠ 0 := by
    intro hL
    have hAne : (A i).Nonempty := by
      by_contra h
      simpa [Set.not_nonempty_iff_eq_empty.mp h] using hzero i
    obtain ⟨y, hy⟩ := hAne
    let z := D (x i) + Pi.single i (y - x i)
    have hz : z ∈ P := by
      intro j hj
      by_cases hji : j = i
      · subst j
        change x i + (Pi.single i (y - x i) : ι → E) i ∈ A i
        simpa using hy
      · change x i + (Pi.single i (y - x i) : ι → E) j ∈ A j
        simpa [Pi.single_eq_of_ne hji] using hx j i hji
    have hvanish : F (Pi.single i (y - x i)) = 0 := by
      have ht := congrArg (fun g : E →L[ℝ] ℝ => g (y - x i)) hL
      simpa [L] using ht
    have hfz := hneg z hz
    simp [z, hD0, hvanish] at hfz
  have hpos (i : ι) (y : E) (hy : y ∈ A i) : 0 < L i y := by
    have hopenim := (L i).isOpenMap_of_ne_zero (hLne i) (A i) (hopen i)
    have hsub : (L i) '' A i ⊆ Ici (0 : ℝ) := by
      rintro _ ⟨t, ht, rfl⟩
      exact hnonneg i t ht
    have hh := interior_maximal hsub hopenim (mem_image_of_mem (L i) hy)
    rwa [interior_Ici] at hh
  have hsum (y : E) : ∑ i, L i y = 0 := by
    calc
      _ = -F (∑ i, Pi.single i y) := by simp [L, map_sum, Finset.sum_neg_distrib]
      _ = 0 := by rw [Finset.univ_sum_single]; exact neg_eq_zero.mpr (hD0 y)
  let G : E →L[ℝ] (ι → ℝ) := ContinuousLinearMap.pi L
  have hmem : (0 : ι → ℝ) ∈ convexHull ℝ (range (fun j => G (x j))) :=
    zero_mem_convexHull_of_offDiag_nonneg _ (fun j => hsum (x j))
      (fun i j hij => (hpos i (x j) (hx i j hij)).le)
  have himage : (0 : ι → ℝ) ∈ (G : E → (ι → ℝ)) '' convexHull ℝ (range x) := by
    change (0 : ι → ℝ) ∈ G.toLinearMap '' convexHull ℝ (range x)
    rw [G.toLinearMap.image_convexHull, ← Set.range_comp]
    exact hmem
  obtain ⟨y, hy, hy0⟩ := himage
  obtain ⟨i, hi⟩ := hcover y (convexHull_min (range_subset_iff.mpr hxK) hK hy)
  have hz : L i y = 0 := congrFun hy0 i
  exact (hpos i y hi).ne' hz

end LocalHalfspaceSweep

namespace LocalHalfspaceSweep
open Set

theorem no_single_face_cut_at
    {ι E : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (A : ι → Set E) (p : E) (x : ι → E)
    (hK : Convex ℝ K) (hopen : ∀ i, IsOpen (A i)) (hcv : ∀ i, Convex ℝ (A i))
    (hp : ∀ i, p ∈ closure (A i))
    (hxK : ∀ i, x i ∈ K) (hx : ∀ i j, i ≠ j → x j ∈ A i)
    (hcover : ∀ y ∈ K, ∃ i, y ∈ A i)
    (hempty : ¬ ∃ y : E, ∀ i, y ∈ A i) : False := by
  let T : E → E := fun z => p + z
  have hT : Continuous T := continuous_const.add continuous_id
  have hcancel (z : E) : T (z - p) = z := by
    change p + (z - p) = z
    rw [add_comm, sub_add_cancel]
  refine no_single_face_cut (T ⁻¹' K) (fun i => T ⁻¹' A i) (fun i => x i - p)
    (hK.translate_preimage_right p) (fun i => (hopen i).preimage hT)
    (fun i => (hcv i).translate_preimage_right p) ?_ ?_ ?_ ?_ ?_
  · intro i
    rw [Metric.mem_closure_iff]
    intro r hr
    obtain ⟨y, hy, hyr⟩ := Metric.mem_closure_iff.mp (hp i) r hr
    refine ⟨y - p, ?_, ?_⟩
    · change T (y - p) ∈ A i
      rwa [hcancel]
    · simpa [dist_comm (0 : E), dist_zero_right, dist_eq_norm, norm_sub_rev] using hyr
  · intro i
    change T (x i - p) ∈ K
    rw [hcancel]
    exact hxK i
  · intro i j hij
    change T (x j - p) ∈ A i
    rw [hcancel]
    exact hx i j hij
  · intro y hy
    exact hcover (T y) hy
  · rintro ⟨y, hy⟩
    exact hempty ⟨T y, hy⟩

theorem ball_avoiding_outside_closures
    {ι E : Type*} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace E]
    (V : ι → Set E) (σ : Finset ι) (p : E)
    (hp : ∀ i, i ∉ σ → p ∉ closure (V i)) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.ball p r, ∀ i, i ∉ σ → y ∉ closure (V i) := by
  let J := Finset.univ.filter (· ∉ σ)
  let B := ⋂ i ∈ J, (closure (V i))ᶜ
  have hopen : IsOpen B :=
    isOpen_biInter_finset fun i _ => isClosed_closure.isOpen_compl
  have hpB : p ∈ B := mem_iInter₂.mpr fun i hi => hp i (Finset.mem_filter.mp hi).2
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hopen p hpB
  exact ⟨r, hr, fun y hy i hi => mem_iInter₂.mp (hsub hy) i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)⟩


end LocalHalfspaceSweep


open Set

namespace LocalHalfspaceSweep

theorem near_support_witness
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ι → Set E) (B : Set E) (f : E →L[ℝ] ℝ) (p q : E) (b : ℝ)
    (hopen : ∀ i, IsOpen (A i)) (hconv : ∀ i, Convex ℝ (A i))
    (hp : ∀ i, p ∈ closure (A i)) (hq : ∀ i, q ∈ A i)
    (hB : IsOpen B) (hpB : p ∈ B) (hfp : f p = b) (hfq : b < f q) :
    ∃ y ∈ B, b < f y ∧ ∀ i, y ∈ A i := by
  obtain ⟨r, hr, hrB⟩ := Metric.isOpen_iff.mp hB p hpB
  let k : ℝ := ‖q - p‖
  have hk : 0 ≤ k := norm_nonneg _
  have hd : 0 < 2 * (1 + k) := by linarith
  let s : ℝ := min (1 / 2) (r / (2 * (1 + k)))
  have hs : 0 < s := lt_min (by norm_num) (div_pos hr hd)
  have hs1 : s ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hsR : s * (2 * (1 + k)) ≤ r :=
    (le_div_iff₀ hd).mp (min_le_right _ _)
  have hsK : s * k < r := by nlinarith [mul_nonneg hs.le hk]
  let y := p + s • (q - p)
  refine ⟨y, hrB ?_, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    change ‖p + s • (q - p) - p‖ < r
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    exact hsK
  · change b < f (p + s • (q - p))
    simp only [map_add, map_smul, map_sub, smul_eq_mul, hfp]
    exact lt_add_of_pos_right b (mul_pos hs (sub_pos.mpr hfq))
  · intro i
    have hy := (hconv i).add_smul_sub_mem_interior' (hp i)
      (by rw [(hopen i).interior_eq]; exact hq i) ⟨hs, hs1⟩
    exact interior_subset hy

theorem mem_closure_common_strict_cut
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ι → Set E) (B : Set E) (f : E →L[ℝ] ℝ) (p q : E) (b : ℝ)
    (hopen : ∀ i, IsOpen (A i)) (hconv : ∀ i, Convex ℝ (A i))
    (hp : ∀ i, p ∈ closure (A i)) (hq : ∀ i, q ∈ A i)
    (hB : IsOpen B) (hpB : p ∈ B) (hfp : f p = b) (hfq : b < f q) :
    p ∈ closure {y | y ∈ B ∧ b < f y ∧ ∀ i, y ∈ A i} := by
  rw [Metric.mem_closure_iff]
  intro r hr
  obtain ⟨y, hy, hfy, hyA⟩ :=
    near_support_witness A (B ∩ Metric.ball p r) f p q b hopen hconv hp hq
      (hB.inter Metric.isOpen_ball) ⟨hpB, Metric.mem_ball_self hr⟩ hfp hfq
  exact ⟨y, ⟨hy.1, hfy, hyA⟩, by simpa only [dist_comm] using (Metric.mem_ball.mp hy.2)⟩


end LocalHalfspaceSweep


open Set

namespace LocalHalfspaceSweep

variable {E ι : Type*}

def FaceWitness (D : Set E) (A : ι → Set E) (s : Finset ι) : Prop :=
  ∃ x ∈ D, ∀ i ∈ s, x ∈ A i

theorem faceWitness_downward {D : Set E} {A : ι → Set E} {s t : Finset ι}
    (h : FaceWitness D A t) (hst : s ⊆ t) : FaceWitness D A s := by
  obtain ⟨x, hx, hxA⟩ := h
  exact ⟨x, hx, fun i hi => hxA i (hst hi)⟩

theorem faceWitness_iff_restricted_nerve
    [AddCommGroup E] [Module ℝ E] [DecidableEq ι] (D : Set E) (A : ι → Set E)
    (hD : D ⊆ ⋃ i, A i) (s : Finset ι) :
    FaceWitness D A s ↔
      (if s = ∅ then convexHull ℝ (⋃ i, A i ∩ D)
        else {x | ∀ i ∈ s, x ∈ A i ∩ D}).Nonempty := by
  classical
  by_cases he : s = ∅
  · rw [if_pos he, convexHull_nonempty_iff]
    subst s
    constructor
    · rintro ⟨x, hx, _⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hD hx)
      exact ⟨x, mem_iUnion.mpr ⟨i, hi, hx⟩⟩
    · rintro ⟨x, hx⟩
      obtain ⟨i, _, hxD⟩ := mem_iUnion.mp hx
      exact ⟨x, hxD, by simp⟩
  · rw [if_neg he]
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr he
    constructor
    · rintro ⟨x, hx, hxA⟩
      exact ⟨x, fun i hi => ⟨hxA i hi, hx⟩⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, (hx j hj).2, fun i hi => (hx i hi).1⟩

theorem exists_missing_facet [Finite ι] {D H : Set E} {A : ι → Set E}
    {s : Finset ι} (hs : FaceWitness D A s) (hmiss : ¬ FaceWitness H A s) :
    ∃ t : Finset ι, s ⊆ t ∧ Maximal (FaceWitness D A) t ∧ ¬ FaceWitness H A t := by
  classical
  let := Fintype.ofFinite ι
  have hs' : s ∈ {x | FaceWitness D A x} := hs
  obtain ⟨t, hst, ht⟩ := (Set.toFinite {x : Finset ι | FaceWitness D A x}).exists_le_maximal hs'
  exact ⟨t, hst, ht, fun h => hmiss (faceWitness_downward h hst)⟩

theorem distinct_facet_sections_disjoint {D : Set E} {A : ι → Set E} {s t : Finset ι}
    (hs : Maximal (FaceWitness D A) s) (ht : Maximal (FaceWitness D A) t) (hne : s ≠ t) :
    Disjoint {x | x ∈ D ∧ ∀ i ∈ s, x ∈ A i}
      {x | x ∈ D ∧ ∀ i ∈ t, x ∈ A i} := by
  classical
  rw [Set.disjoint_left]
  intro x hxs hxt
  have hst : FaceWitness D A (s ∪ t) := by
    refine ⟨x, hxs.1, ?_⟩
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact hxs.2 i hi
    · exact hxt.2 i hi
  have h₁ : s ∪ t ⊆ s := hs.2 hst Finset.subset_union_left
  have h₂ : s ∪ t ⊆ t := ht.2 hst Finset.subset_union_right
  exact hne (Finset.Subset.antisymm (Finset.subset_union_left.trans h₂)
    (Finset.subset_union_right.trans h₁))


end LocalHalfspaceSweep

namespace LocalHalfspaceSweep
open Set

theorem localize_surviving_face
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D B : Set E) (V : ι → Set E) (σ F : Finset ι)
    (f : E →L[ℝ] ℝ) (b : ℝ) (p : E)
    (hoD : IsOpen D) (hcD : Convex ℝ D)
    (hoV : ∀ i, IsOpen (V i)) (hcV : ∀ i, Convex ℝ (V i))
    (hoB : IsOpen B) (hpB : p ∈ B) (hfp : f p = b) (hF : F ⊆ σ)
    (hp : p ∈ closure (D ∩ ⋂ i ∈ σ, V i))
    (hq : FaceWitness (D ∩ {x | b < f x}) V F) :
    p ∈ closure {y | y ∈ (D ∩ {x | b < f x}) ∩ B ∧ ∀ i ∈ F, y ∈ V i} := by
  let O := D ∩ ⋂ i ∈ F, V i
  have ho : IsOpen O := hoD.inter (isOpen_biInter_finset fun i _ => hoV i)
  have hc : Convex ℝ O := hcD.inter (convex_iInter₂ fun i _ => hcV i)
  have hpO : p ∈ closure O := by
    apply closure_mono ?_ hp
    intro z hz
    exact ⟨hz.1, mem_iInter₂.mpr fun i hi => mem_iInter₂.mp hz.2 i (hF hi)⟩
  obtain ⟨q, hqD, hqV⟩ := hq
  have hqO : q ∈ O := ⟨hqD.1, mem_iInter₂.mpr hqV⟩
  refine closure_mono ?_ (mem_closure_common_strict_cut (fun _ : Unit => O)
    B f p q b (fun _ => ho) (fun _ => hc) (fun _ => hpO) (fun _ => hqO)
    hoB hpB hfp hqD.2)
  intro y hy
  exact ⟨⟨⟨(hy.2.2 ()).1, hy.2.1⟩, hy.1⟩,
    fun i hi => mem_iInter₂.mp (hy.2.2 ()).2 i hi⟩

theorem some_proper_face_lost
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι]
    (D : Set E) (V : ι → Set E) (σ : Finset ι) (f : E →L[ℝ] ℝ) (b : ℝ) (p : E)
    (hoD : IsOpen D) (hcD : Convex ℝ D)
    (hoV : ∀ i, IsOpen (V i)) (hcV : ∀ i, Convex ℝ (V i))
    (hcover : ∀ y ∈ D, ∃ i, y ∈ V i)
    (hσ : σ.Nonempty) (hfp : f p = b)
    (hp : p ∈ closure (D ∩ ⋂ i ∈ σ, V i))
    (hout : ∀ i, i ∉ σ → p ∉ closure (V i))
    (hlost : ¬ FaceWitness (D ∩ {x | b < f x}) V σ) :
    ∃ F ⊂ σ, ¬ FaceWitness (D ∩ {x | b < f x}) V F := by
  classical
  by_contra! hall
  obtain ⟨r, hr, havoid⟩ := ball_avoiding_outside_closures V σ p hout
  let B := Metric.ball p r
  let K := (D ∩ {x | b < f x}) ∩ B
  have hoK : IsOpen K := (hoD.inter (isOpen_lt continuous_const f.continuous)).inter
    Metric.isOpen_ball
  have hcK : Convex ℝ K := (hcD.inter (convex_halfSpace_gt f.toLinearMap.isLinear b)).inter
    (convex_ball p r)
  have hlocal (F : Finset ι) (hF : F ⊂ σ) :
      p ∈ closure {y | y ∈ K ∧ ∀ i ∈ F, y ∈ V i} :=
    localize_surviving_face D B V σ F f b p hoD hcD hoV hcV
      Metric.isOpen_ball (Metric.mem_ball_self hr) hfp hF.le hp (hall F hF)
  have cover (y : E) (hy : y ∈ K) : ∃ i : σ, y ∈ V i := by
    obtain ⟨i, hi⟩ := hcover y hy.1.1
    have his : i ∈ σ := by
      by_contra hn
      exact havoid y hy.2 i hn (subset_closure hi)
    exact ⟨⟨i, his⟩, hi⟩
  let A : σ → Set E := fun i => K ∩ V i
  have hcl (i : σ) : p ∈ closure (A i) := by
    have hsub : ({i.val} : Finset ι) ⊆ σ := Finset.singleton_subset_iff.mpr i.property
    by_cases he : ({i.val} : Finset ι) = σ
    · have hproper : (∅ : Finset ι) ⊂ σ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.empty_subset _, Ne.symm hσ.ne_empty⟩
      apply closure_mono ?_ (hlocal ∅ hproper)
      intro y hy
      obtain ⟨j, hj⟩ := cover y hy.1
      have hjm : j.val ∈ ({i.val} : Finset ι) := by
        rw [he]
        exact j.property
      have hjv : j.val = i.val := Finset.mem_singleton.mp hjm
      exact ⟨hy.1, by simpa only [hjv] using hj⟩
    · apply closure_mono ?_ (hlocal {i.val} (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, he⟩))
      intro y hy
      exact ⟨hy.1, hy.2 i.val (Finset.mem_singleton_self _)⟩
  have hx (j : σ) : ∃ y ∈ K, ∀ i : σ, i ≠ j → y ∈ A i := by
    have hproper : σ.erase j.val ⊂ σ := Finset.erase_ssubset j.property
    have hn := (closure_nonempty_iff.mp ⟨p, hlocal _ hproper⟩)
    obtain ⟨y, hy⟩ := hn
    refine ⟨y, hy.1, fun i hij => ⟨hy.1, hy.2 i.val ?_⟩⟩
    exact Finset.mem_erase.mpr ⟨fun he => hij (Subtype.ext he), i.property⟩
  choose x hxK hxA using hx
  let : Nonempty σ := ⟨⟨hσ.choose, hσ.choose_spec⟩⟩
  apply no_single_face_cut_at K A p x hcK
    (fun i => hoK.inter (hoV i)) (fun i => hcK.inter (hcV i))
    hcl hxK (fun i j hij => hxA j i hij)
    (fun y hy => (cover y hy).imp (fun _ hi => ⟨hy, hi⟩))
  rintro ⟨y, hy⟩
  exact hlost ⟨y, (hy ⟨hσ.choose, hσ.choose_spec⟩).1.1,
    fun i hi => (hy ⟨i, hi⟩).2⟩


end LocalHalfspaceSweep

namespace LocalHalfspaceSweep

open Set

theorem restore_face_near_support
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq ι]
    (U V : ι → Set E) (D : Set E) (τ γ σ : Finset ι)
    (f : E →L[ℝ] ℝ) (p q : E) (b : ℝ)
    (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i))
    (hcv : ∀ i, Convex ℝ (V i)) (hclose : ∀ i, closure (V i) ⊆ U i)
    (hopenD : IsOpen D) (hconvD : Convex ℝ D)
    (hγσ : γ ⊆ σ)
    (hp : p ∈ closure (D ∩ ⋂ i ∈ σ, V i))
    (hqD : q ∈ D) (hq : ∀ i ∈ γ ∩ τ, q ∈ V i)
    (hfp : f p = b) (hfq : b < f q) :
    ∃ y ∈ D, b < f y ∧ ∀ i ∈ γ, y ∈ (if i ∈ τ then V i else U i) := by
  let O := D ∩ ⋂ i ∈ γ ∩ τ, V i
  let B := ⋂ i ∈ γ \ τ, U i
  have ho : IsOpen O := hopenD.inter (isOpen_biInter_finset fun i _ => hV i)
  have hc : Convex ℝ O := hconvD.inter (convex_iInter₂ fun i _ => hcv i)
  have hB : IsOpen B := isOpen_biInter_finset fun i _ => hU i
  have hpO : p ∈ closure O := by
    apply closure_mono ?_ hp
    intro z hz
    refine ⟨hz.1, mem_iInter₂.mpr ?_⟩
    intro i hi
    exact mem_iInter₂.mp hz.2 i (hγσ (Finset.mem_inter.mp hi).1)
  have hpB : p ∈ B := by
    apply mem_iInter₂.mpr
    intro i hi
    apply hclose i
    apply closure_mono ?_ hp
    intro z hz
    exact mem_iInter₂.mp hz.2 i (hγσ (Finset.mem_sdiff.mp hi).1)
  have hqO : q ∈ O := ⟨hqD, mem_iInter₂.mpr hq⟩
  obtain ⟨y, hyB, hyf, hy⟩ :=
    near_support_witness (fun _ : Unit => O) B f p q b
      (fun _ => ho) (fun _ => hc) (fun _ => hpO) (fun _ => hqO) hB hpB hfp hfq
  refine ⟨y, (hy ()).1, hyf, ?_⟩
  intro i hi
  by_cases ht : i ∈ τ
  · rw [if_pos ht]
    exact mem_iInter₂.mp (hy ()).2 i (Finset.mem_inter.mpr ⟨hi, ht⟩)
  · rw [if_neg ht]
    exact mem_iInter₂.mp hyB i (Finset.mem_sdiff.mpr ⟨hi, ht⟩)


end LocalHalfspaceSweep

namespace LocalHalfspaceSweep
open Set

def switchedCover {E ι : Type*} [DecidableEq ι] (U V : ι → Set E)
    (τ : Finset ι) (i : ι) : Set E := if i ∈ τ then V i else U i

theorem restore_nerve_deletes_exactly_cofaces
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq ι]
    (U V : ι → Set E) (P D : Set E) (τ σ : Finset ι)
    (f : E →L[ℝ] ℝ) (b : ℝ) (p : E)
    (hopenU : ∀ i, IsOpen (U i)) (hopenV : ∀ i, IsOpen (V i))
    (hcv : ∀ i, Convex ℝ (V i)) (hclose : ∀ i, closure (V i) ⊆ U i)
    (hopenD : IsOpen D) (hconvD : Convex ℝ D) (hDP : D ⊆ P)
    (hp : p ∈ closure (D ∩ ⋂ i ∈ σ, V i)) (hfp : f p = b)
    (hlost : ¬ FaceWitness (D ∩ {x | b < f x}) V τ)
    (hsmall : ∀ t ⊂ τ, FaceWitness (D ∩ {x | b < f x}) V t)
    (hunique : ∀ γ, FaceWitness P U γ → ¬ FaceWitness (D ∩ {x | b < f x}) V γ → γ ⊆ σ)
    (γ : Finset ι) :
    FaceWitness (D ∩ {x | b < f x}) (switchedCover U V τ) γ ↔
      FaceWitness P U γ ∧ ¬ τ ⊆ γ := by
  have hVI (i : ι) : V i ⊆ U i := fun _ hv => hclose i (subset_closure hv)
  constructor
  · rintro ⟨y, hy, hyA⟩
    refine ⟨⟨y, hDP hy.1, ?_⟩, ?_⟩
    · intro i hi
      have h := hyA i hi
      by_cases ht : i ∈ τ
      · exact hVI i (by simpa [switchedCover, ht] using h)
      · simpa [switchedCover, ht] using h
    · intro hsub
      exact hlost ⟨y, hy, fun i hi => by simpa [switchedCover, hi] using hyA i (hsub hi)⟩
  · rintro ⟨hγ, hτγ⟩
    by_cases hstay : FaceWitness (D ∩ {x | b < f x}) V γ
    · obtain ⟨y, hy, hyV⟩ := hstay
      refine ⟨y, hy, fun i hi => ?_⟩
      by_cases ht : i ∈ τ
      · simpa [switchedCover, ht] using hyV i hi
      · simpa [switchedCover, ht] using hVI i (hyV i hi)
    · have hss : γ ∩ τ ⊂ τ := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨Finset.inter_subset_right, ?_⟩
        intro he
        apply hτγ
        rw [← he]
        exact Finset.inter_subset_left
      obtain ⟨q, hq, hqV⟩ := hsmall _ hss
      obtain ⟨y, hyD, hyf, hyA⟩ := restore_face_near_support U V D τ γ σ f p q b
        hopenU hopenV hcv hclose hopenD hconvD (hunique γ hγ hstay) hp hq.1 hqV hfp hq.2
      exact ⟨y, ⟨hyD, hyf⟩, hyA⟩

theorem guarded_terminal_nerve
    {E ι : Type*} [DecidableEq ι] (U V : ι → Set E)
    (P D H J : Set E) (τ γ : Finset ι)
    (hVU : ∀ i, V i ⊆ U i) (hDP : D ⊆ P)
    (hguard : D ∩ H ⊆ J)
    (hretain : FaceWitness (P ∩ H) U γ → FaceWitness (D ∩ H) V γ) :
    FaceWitness ((D ∩ J) ∩ H) (switchedCover U V τ) γ ↔ FaceWitness (P ∩ H) U γ := by
  constructor
  · rintro ⟨y, hy, hyA⟩
    refine ⟨y, ⟨hDP hy.1.1, hy.2⟩, fun i hi => ?_⟩
    by_cases ht : i ∈ τ
    · exact hVU i (by simpa [switchedCover, ht] using hyA i hi)
    · simpa [switchedCover, ht] using hyA i hi
  · intro h
    obtain ⟨y, hy, hyV⟩ := hretain h
    refine ⟨y, ⟨⟨hy.1, hguard hy⟩, hy.2⟩, fun i hi => ?_⟩
    by_cases ht : i ∈ τ
    · simpa [switchedCover, ht] using hyV i hi
    · simpa [switchedCover, ht] using hVU i (hyV i hi)

theorem switched_restriction_covers
    {E ι : Type*} [DecidableEq ι] (U V : ι → Set E)
    (D J : Set E) (τ : Finset ι)
    (hVU : ∀ i, V i ⊆ U i) (hcover : D ⊆ ⋃ i, V i) :
    (⋃ i, switchedCover U V τ i ∩ (D ∩ J)) = D ∩ J := by
  ext y
  constructor
  · intro hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    exact hi.2
  · intro hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hy.1)
    refine mem_iUnion.mpr ⟨i, ?_, hy⟩
    by_cases ht : i ∈ τ
    · simpa [switchedCover, ht] using hi
    · simpa [switchedCover, ht] using hVU i hi


end LocalHalfspaceSweep

namespace LocalHalfspaceSweep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def erode (U : Set E) (r : ℝ) : Set E :=
  {x | Metric.ball x r ⊆ U}

omit [NormedSpace ℝ E] in
theorem isClosed_erode (U : Set E) (r : ℝ) : IsClosed (erode U r) := by
  apply isOpen_compl_iff.mp
  rw [Metric.isOpen_iff]
  intro x hx
  change ¬ (Metric.ball x r ⊆ U) at hx
  obtain ⟨y, hy, hyU⟩ := Set.not_subset.mp hx
  change dist y x < r at hy
  refine ⟨r - dist y x, sub_pos.mpr hy, ?_⟩
  intro z hz
  change dist z x < r - dist y x at hz
  change ¬ (Metric.ball z r ⊆ U)
  intro hsub
  apply hyU
  apply hsub
  change dist y z < r
  have h := dist_triangle y x z
  rw [dist_comm x z] at h
  linarith

theorem convex_erode (U : Set E) (r : ℝ) (hU : Convex ℝ U) :
    Convex ℝ (erode U r) := by
  intro x hx y hy a b ha hb hab
  change Metric.ball x r ⊆ U at hx
  change Metric.ball y r ⊆ U at hy
  intro z hz
  let w := z - (a • x + b • y)
  have hw : ‖w‖ < r := by simpa [w, Metric.mem_ball, dist_eq_norm] using hz
  have hxw : x + w ∈ U := hx (by
    change dist (x + w) x < r
    simpa [dist_eq_norm, add_comm x w] using hw)
  have hyw : y + w ∈ U := hy (by
    change dist (y + w) y < r
    simpa [dist_eq_norm, add_comm y w] using hw)
  have h := hU hxw hyw ha hb hab
  have heq : a • (x + w) + b • (y + w) = z := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
    dsimp [w]
    rw [add_comm, sub_add_cancel]
  simpa only [heq] using h

omit [NormedSpace ℝ E] in
theorem erode_subset {U : Set E} {r : ℝ} (hr : 0 < r) :
    erode U r ⊆ U :=
  fun _ hx => hx (Metric.mem_ball_self hr)

omit [NormedSpace ℝ E] in
theorem mem_interior_erode {U : Set E} {x : E} {r s : ℝ} (hrs : r < s)
    (hx : Metric.ball x s ⊆ U) : x ∈ interior (erode U r) := by
  apply mem_interior_iff_mem_nhds.mpr
  refine Metric.mem_nhds_iff.mpr ⟨s - r, sub_pos.mpr hrs, ?_⟩
  intro z hz y hy
  apply hx
  change dist z x < s - r at hz
  change dist y z < r at hy
  change dist y x < s
  have h := dist_triangle y z x
  linarith


/-- Refine an open convex cover on a specified compact convex core, preserving
witnesses with a uniform open-ball margin. -/
theorem compact_erode_refinement {ι κ : Type*} (C : Set E) (U : ι → Set E)
    (x : κ → E) (J : κ → Set ι) (s : ℝ) (hs : 0 < s)
    (hC : IsCompact C) (hCv : Convex ℝ C) (hO : ∀ i, IsOpen (U i))
    (hU : ∀ i, Convex ℝ (U i)) (hcov : C ⊆ ⋃ i, U i)
    (hX : ∀ j, x j ∈ interior C)
    (hW : ∀ j i, i ∈ J j → Metric.ball (x j) s ⊆ U i) :
    ∃ V : ι → Set E,
      (∀ i, IsOpen (V i) ∧ Convex ℝ (V i) ∧ IsCompact (closure (V i)) ∧
        closure (V i) ⊆ U i) ∧
      (⋃ i, V i) = interior C ∧
      ∀ j i, i ∈ J j → x j ∈ V i := by
  obtain ⟨δ, hδ, hL⟩ := lebesgue_number_lemma_of_metric hC hO hcov
  let r := min δ s / 2
  have hm : 0 < min δ s := lt_min hδ hs
  have hr : 0 < r := by dsimp [r]; linarith
  have hrm : r < min δ s := by dsimp [r]; linarith
  have hrδ : r < δ := hrm.trans_le (min_le_left _ _)
  have hrs : r < s := hrm.trans_le (min_le_right _ _)
  let P : ι → Set E := fun i => C ∩ erode (U i) r
  let V : ι → Set E := fun i => interior (P i)
  have hcl (i : ι) : closure (V i) ⊆ P i :=
    closure_minimal interior_subset (hC.isClosed.inter (isClosed_erode _ _))
  refine ⟨V, ?_, ?_, ?_⟩
  · intro i
    refine ⟨isOpen_interior, (hCv.inter (convex_erode _ _ (hU i))).interior, ?_, ?_⟩
    · exact hC.of_isClosed_subset isClosed_closure ((hcl i).trans inter_subset_left)
    · exact (hcl i).trans (inter_subset_right.trans (erode_subset hr))
  · apply Subset.antisymm
    · apply iUnion_subset
      intro i
      exact interior_mono inter_subset_left
    · intro y hy
      obtain ⟨i, hi⟩ := hL y (interior_subset hy)
      apply mem_iUnion.mpr
      refine ⟨i, ?_⟩
      change y ∈ interior (C ∩ erode (U i) r)
      rw [interior_inter]
      exact ⟨hy, mem_interior_erode hrδ hi⟩
  · intro j i hi
    change x j ∈ interior (C ∩ erode (U i) r)
    rw [interior_inter]
    exact ⟨hX j, mem_interior_erode hrs (hW j i hi)⟩


open scoped Pointwise

/-- A compact convex core containing a given finite set in its interior. -/
theorem exists_compact_convex_core [ProperSpace E] (W S : Set E)
    (hW : IsOpen W) (hCv : Convex ℝ W) (hS : S.Finite) (hsub : S ⊆ W) :
    ∃ C : Set E, IsCompact C ∧ Convex ℝ C ∧ C ⊆ W ∧ S ⊆ interior C := by
  let K := convexHull ℝ S
  have hK : K ⊆ W := convexHull_min hsub hCv
  have hKU : K ⊆ ⋃ _ : Unit, W := fun y hy => mem_iUnion.mpr ⟨(), hK hy⟩
  obtain ⟨δ, hδ, hL⟩ :=
    lebesgue_number_lemma_of_metric (hS.isCompact_convexHull ℝ) (fun _ : Unit => hW) hKU
  let r := δ / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hrδ : r < δ := by dsimp [r]; linarith
  let C := K + Metric.closedBall (0 : E) r
  refine ⟨C, (hS.isCompact_convexHull ℝ).add (isCompact_closedBall _ _),
    (convex_convexHull ℝ S).add (convex_closedBall _ _), ?_, ?_⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨_, h⟩ := hL a ha
    apply h
    change dist (a + b) a < δ
    rw [dist_eq_norm, add_comm a b, add_sub_cancel_right]
    exact (by simpa [dist_eq_norm] using hb : ‖b‖ ≤ r).trans_lt hrδ
  · intro x hx
    apply mem_interior_iff_mem_nhds.mpr
    refine Metric.mem_nhds_iff.mpr ⟨r, hr, ?_⟩
    intro y hy
    refine ⟨x, subset_convexHull ℝ S hx, y - x, ?_, by change x + (y - x) = y; rw [add_comm, sub_add_cancel]⟩
    change dist (y - x) 0 ≤ r
    rw [dist_zero_right]
    exact (by simpa [dist_eq_norm, Metric.mem_ball] using hy : ‖y-x‖ < r).le


/-- Common open witnesses let closure commute with this intersection. -/
theorem closure_iInter_of_open_convex {ι : Type*} (U : ι → Set E)
    (hO : ∀ i, IsOpen (U i)) (hC : ∀ i, Convex ℝ (U i))
    (hW : (⋂ i, U i).Nonempty) :
    closure (⋂ i, U i) = ⋂ i, closure (U i) := by
  apply Subset.antisymm
  · intro p hp
    exact mem_iInter.mpr fun i => closure_mono (iInter_subset U i) hp
  · intro p hp
    obtain ⟨q, hq⟩ := hW
    have hs : openSegment ℝ p q ⊆ ⋂ i, U i := by
      intro z hz
      refine mem_iInter.mpr fun i => ?_
      have hqi : q ∈ interior (U i) := by
        rw [(hO i).interior_eq]
        exact mem_iInter.mp hq i
      have hzi := (hC i).openSegment_closure_interior_subset_interior
        (mem_iInter.mp hp i) hqi hz
      exact interior_subset hzi
    exact closure_mono hs (segment_subset_closure_openSegment (left_mem_segment ℝ p q))


/-- A finite list of face witnesses can be retained in a compactly
contained convex refinement, with no polytope approximation. -/
theorem finite_witness_refinement [ProperSpace E] {ι κ : Type*} [Fintype κ]
    (U : ι → Set E) (x : κ → E) (J : κ → Finset ι)
    (hO : ∀ i, IsOpen (U i)) (hU : ∀ i, Convex ℝ (U i))
    (hCv : Convex ℝ (⋃ i, U i)) (hX : ∀ j, x j ∈ ⋃ i, U i)
    (hW : ∀ j i, i ∈ J j → x j ∈ U i) :
    ∃ C : Set E, ∃ V : ι → Set E,
      IsCompact C ∧ Convex ℝ C ∧ C ⊆ (⋃ i, U i) ∧
      (∀ i, IsOpen (V i) ∧ Convex ℝ (V i) ∧ IsCompact (closure (V i)) ∧
        closure (V i) ⊆ U i) ∧ (⋃ i, V i) = interior C ∧
      ∀ j i, i ∈ J j → x j ∈ V i := by
  classical
  obtain ⟨C, hc, hcv, hsub, hint⟩ := exists_compact_convex_core (⋃ i, U i) (range x)
    (isOpen_iUnion hO) hCv (finite_range x) (range_subset_iff.mpr hX)
  have hb (j : κ) : ∃ r > 0, Metric.ball (x j) r ⊆ ⋂ i ∈ J j, U i := by
    have ho : IsOpen (⋂ i ∈ J j, U i) := isOpen_biInter_finset fun i _ => hO i
    exact Metric.mem_nhds_iff.mp (ho.mem_nhds (mem_iInter₂.mpr (hW j)))
  choose r hr hs using hb
  have hm : ∃ s > 0, ∀ j, s ≤ r j := by
    cases isEmpty_or_nonempty κ with
    | inl he =>
      let _ := he
      exact ⟨1, zero_lt_one, fun j => isEmptyElim j⟩
    | inr hn =>
      let _ := hn
      obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
      exact ⟨r j, hr j, fun k => hj k (Finset.mem_univ k)⟩
  obtain ⟨s, hpos, hle⟩ := hm
  obtain ⟨V, hV, heq, hVw⟩ := compact_erode_refinement C U x
    (fun j => (J j : Set ι)) s hpos hc hcv hO hU hsub
    (fun j => hint ⟨j, rfl⟩) (fun j i hi =>
      (Metric.ball_subset_ball (hle j)).trans ((hs j).trans (iInter₂_subset i hi)))
  exact ⟨C, V, hc, hcv, hsub, hV, heq, hVw⟩

end LocalHalfspaceSweep

namespace LocalHalfspaceSweep
open Set

theorem finite_tagged_nerve_refinement
    {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [Fintype ι] [Fintype κ]
    (U : ι → Set E) (T : κ → Set E)
    (hO : ∀ i, IsOpen (U i)) (hU : ∀ i, Convex ℝ (U i))
    (hCv : Convex ℝ (⋃ i, U i)) (hT : ∀ k, T k ⊆ ⋃ i, U i) :
    ∃ C : Set E, ∃ V : ι → Set E,
      IsCompact C ∧ Convex ℝ C ∧ C ⊆ (⋃ i, U i) ∧
      (∀ i, IsOpen (V i) ∧ Convex ℝ (V i) ∧ IsCompact (closure (V i)) ∧
        closure (V i) ⊆ U i) ∧ (⋃ i, V i) = interior C ∧
      (∀ k s, FaceWitness (interior C ∩ T k) V s ↔ FaceWitness (T k) U s) := by
  classical
  let I := {z : κ × Finset ι // z.2.Nonempty ∧ FaceWitness (T z.1) U z.2}
  let : Fintype I := Fintype.ofFinite I
  have hw : ∀ j : I, ∃ x ∈ T j.val.1, ∀ i ∈ j.val.2, x ∈ U i :=
    fun j => j.property.2
  choose x hxT hxU using hw
  obtain ⟨C, V, hc, hcv, hsub, hv, heq, hxV⟩ :=
    finite_witness_refinement U x (fun j => j.val.2) hO hU hCv
      (fun j => hT j.val.1 (hxT j)) hxU
  have retain (k : κ) (s : Finset ι) (hs : s.Nonempty) (h : FaceWitness (T k) U s) :
      FaceWitness (interior C ∩ T k) V s := by
    let j : I := ⟨(k,s), hs, h⟩
    obtain ⟨i, hi⟩ := hs
    have hxC : x j ∈ interior C := by
      rw [← heq]
      exact mem_iUnion.mpr ⟨i, hxV j i hi⟩
    exact ⟨x j, ⟨hxC, hxT j⟩, hxV j⟩
  refine ⟨C, V, hc, hcv, hsub, hv, heq, fun k s => ⟨?_, ?_⟩⟩
  · rintro ⟨y, hy, hyV⟩
    exact ⟨y, hy.2, fun i hi => (hv i).2.2.2 (subset_closure (hyV i hi))⟩
  · intro h
    by_cases hs : s.Nonempty
    · exact retain k s hs h
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      obtain ⟨y, hy, _⟩ := h
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hT k hy)
      have hsing : FaceWitness (T k) U {i} := by
        refine ⟨y, hy, fun j hj => ?_⟩
        rw [Finset.mem_singleton.mp hj]
        exact hi
      exact faceWitness_downward (retain k {i} (Finset.singleton_nonempty i) hsing)
        (Finset.empty_subset _)

theorem compact_refined_facet_section
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U V : ι → Set E) (C : Set E) (σ : Finset ι)
    (hC : IsCompact C) (hopen : ∀ i, IsOpen (V i)) (hconv : ∀ i, Convex ℝ (V i))
    (hV : ∀ i, V i ⊆ interior C) (hcl : ∀ i, closure (V i) ⊆ U i)
    (hσ : σ.Nonempty) (hw : FaceWitness (interior C) V σ) :
    let R : Set E := ⋂ i : σ, V i
    R.Nonempty ∧ R ⊆ interior C ∧
      IsCompact (closure R) ∧ Convex ℝ (closure R) ∧
      closure R ⊆ C ∧ closure R ⊆ {x | ∀ i ∈ σ, x ∈ U i} := by
  let R : Set E := ⋂ i : σ, V i
  change R.Nonempty ∧ R ⊆ interior C ∧
    IsCompact (closure R) ∧ Convex ℝ (closure R) ∧
      closure R ⊆ C ∧ closure R ⊆ {x | ∀ i ∈ σ, x ∈ U i}
  obtain ⟨q, _, hq⟩ := hw
  have hr : R.Nonempty := ⟨q, mem_iInter.mpr fun i => hq i i.property⟩
  obtain ⟨j, hj⟩ := hσ
  have hrC : R ⊆ interior C := fun _ hx => hV j (mem_iInter.mp hx ⟨j,hj⟩)
  have hRC : closure R ⊆ C :=
    closure_minimal (fun _ hx => interior_subset (hrC hx)) hC.isClosed
  have hRconv : Convex ℝ R := convex_iInter fun i => hconv i
  refine ⟨hr, hrC, hC.of_isClosed_subset isClosed_closure hRC, hRconv.closure, hRC, ?_⟩
  have heq : closure R = ⋂ i : σ, closure (V i) :=
    closure_iInter_of_open_convex (fun i : σ => V i)
      (fun i => hopen i) (fun i => hconv i) hr
  rw [heq]
  intro y hy i hi
  exact hcl i (mem_iInter.mp hy ⟨i,hi⟩)



end LocalHalfspaceSweep

open Set
open scoped Topology

namespace LocalHalfspaceSweep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def supportValue (A : Set E) (f : E →L[ℝ] ℝ) : ℝ :=
  sSup (f '' A)

theorem supportValue_attained {A : Set E} (hA : IsCompact A) (hne : A.Nonempty)
    (f : E →L[ℝ] ℝ) :
    ∃ x ∈ A, f x = supportValue A f ∧ ∀ y ∈ A, f y ≤ supportValue A f := by
  have h := hA.image f.continuous
  have hm := h.sSup_mem (hne.image f)
  obtain ⟨x, hx, hfx⟩ := hm
  exact ⟨x, hx, hfx, fun y hy => le_csSup h.bddAbove ⟨y, hy, rfl⟩⟩

/-- Tilting in a strict separating direction breaks a tie in support values. -/
theorem supportValue_lt_of_tilt
    {A B : Set E} (hA : IsCompact A) (hB : IsCompact B)
    (hneA : A.Nonempty) (hneB : B.Nonempty) {f v : E →L[ℝ] ℝ}
    (htie : supportValue A f = supportValue B f)
    {a b : ℝ} (hab : b < a) (hAlo : ∀ x ∈ A, a ≤ v x)
    (hBhi : ∀ y ∈ B, v y ≤ b) {t : ℝ} (ht : 0 < t) :
    supportValue B (f + t • v) < supportValue A (f + t • v) := by
  obtain ⟨x, hx, hxF, _⟩ := supportValue_attained hA hneA f
  obtain ⟨_, _, _, hBx⟩ := supportValue_attained hB hneB f
  obtain ⟨_, _, _, hAt⟩ := supportValue_attained hA hneA (f + t • v)
  obtain ⟨y, hy, hyT, _⟩ := supportValue_attained hB hneB (f + t • v)
  have hxT := hAt x hx
  have hyF := hBx y hy
  have hta := mul_le_mul_of_nonneg_left (hAlo x hx) ht.le
  have htb := mul_le_mul_of_nonneg_left (hBhi y hy) ht.le
  have hstrict := mul_lt_mul_of_pos_left hab ht
  simp only [add_apply, smul_apply, smul_eq_mul] at hxT hyT
  linarith

theorem supportValue_ne_in_ball
    {A B : Set E} (hA : IsCompact A) (hB : IsCompact B)
    (hAc : Convex ℝ A) (hBc : Convex ℝ B)
    (hneA : A.Nonempty) (hneB : B.Nonempty) (hdisj : Disjoint A B)
    (f : E →L[ℝ] ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ g ∈ Metric.ball f r, supportValue A g ≠ supportValue B g := by
  by_cases heq : supportValue A f = supportValue B f
  · obtain ⟨v, b, a, hhi, hab, hlo⟩ :=
      geometric_hahn_banach_compact_closed hBc hB hAc hA.isClosed hdisj.symm
    let t : ℝ := r / (‖v‖ + 1)
    have hden : 0 < ‖v‖ + 1 := by linarith [norm_nonneg v]
    have ht : 0 < t := div_pos hr hden
    refine ⟨f + t • v, ?_, ?_⟩
    · change dist (f + t • v) f < r
      rw [dist_eq_norm, add_comm f (t • v), add_sub_cancel_right, norm_smul,
        Real.norm_eq_abs, abs_of_pos ht]
      have ht' : t * (‖v‖ + 1) = r := div_mul_cancel₀ _ hden.ne'
      rw [mul_add, mul_one] at ht'
      linarith
    · exact (supportValue_lt_of_tilt hA hB hneA hneB heq hab
        (fun x hx => (hlo x hx).le) (fun y hy => (hhi y hy).le) ht).ne'
  · exact ⟨f, Metric.mem_ball_self hr, heq⟩


/-- The support function of a nonempty compact set is continuous in operator norm. -/
theorem continuous_supportValue {A : Set E} (hA : IsCompact A) (hne : A.Nonempty) :
    Continuous (supportValue A) := by
  obtain ⟨R, hR⟩ := hA.isBounded.subset_closedBall (0 : E)
  let M : ℝ := max R 0
  have hM : 0 ≤ M := le_max_right _ _
  have hb (x : E) (hx : x ∈ A) : ‖x‖ ≤ M :=
    (by simpa using (Metric.mem_closedBall.mp (hR hx)) : ‖x‖ ≤ R).trans (le_max_left _ _)
  have hle (f g : E →L[ℝ] ℝ) : supportValue A f - supportValue A g ≤ ‖f - g‖ * M := by
    obtain ⟨x, hx, he, _⟩ := supportValue_attained hA hne f
    obtain ⟨_, _, _, hg⟩ := supportValue_attained hA hne g
    calc
      supportValue A f - supportValue A g ≤ f x - g x := by linarith [hg x hx]
      _ ≤ ‖(f - g) x‖ := by simpa only [sub_apply, Real.norm_eq_abs] using
        (le_abs_self (f x - g x))
      _ ≤ ‖f - g‖ * ‖x‖ := (f - g).le_opNorm x
      _ ≤ ‖f - g‖ * M := mul_le_mul_of_nonneg_left (hb x hx) (norm_nonneg _)
  have hLip : LipschitzWith ⟨M, hM⟩ (supportValue A) := by
    apply LipschitzWith.of_dist_le_mul
    intro f g
    rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs]
    change |supportValue A f - supportValue A g| ≤ M * ‖f - g‖
    rw [mul_comm M, abs_le]
    refine ⟨?_, hle f g⟩
    have hg := hle g f
    rw [norm_sub_rev] at hg
    linarith
  exact hLip.continuous

/-- A finite disjoint family has pairwise distinct support values after an
arbitrarily small perturbation of the original functional. -/
theorem pairwise_supportValues_in_ball
    {ι : Type*} [Fintype ι] (A : ι → Set E)
    (hc : ∀ i, IsCompact (A i)) (hv : ∀ i, Convex ℝ (A i))
    (hn : ∀ i, (A i).Nonempty) (hd : Pairwise fun i j => Disjoint (A i) (A j))
    (f : E →L[ℝ] ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ g ∈ Metric.ball f r, Function.Injective (fun i => supportValue (A i) g) := by
  classical
  let Good : ι × ι → Set (E →L[ℝ] ℝ) :=
    fun p => if p.1 = p.2 then univ else {g | supportValue (A p.1) g ≠ supportValue (A p.2) g}
  have hGood (p : ι × ι) : IsOpen (Good p) ∧ Dense (Good p) := by
    by_cases h : p.1 = p.2
    · simp [Good, h]
    · simp only [Good, if_neg h]
      refine ⟨isOpen_ne_fun (continuous_supportValue (hc _) (hn _))
          (continuous_supportValue (hc _) (hn _)), ?_⟩
      intro b
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨g, hg, hne⟩ := supportValue_ne_in_ball (hc _) (hc _) (hv _) (hv _)
        (hn _) (hn _) (hd h) b hε
      exact ⟨g, hne, by simpa only [Metric.mem_ball, dist_comm] using hg⟩
  have hfinite (s : Finset (ι × ι)) :
      IsOpen (⋂ p ∈ s, Good p) ∧ Dense (⋂ p ∈ s, Good p) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert p s hp ih =>
      rw [Finset.set_biInter_insert]
      exact ⟨(hGood p).1.inter ih.1, (hGood p).2.inter_of_isOpen_left ih.2 (hGood p).1⟩
  have hmem : f ∈ closure (⋂ p ∈ (Finset.univ : Finset (ι × ι)), Good p) :=
    (hfinite Finset.univ).2 f
  obtain ⟨g, hg, hgdist⟩ := Metric.mem_closure_iff.mp hmem r hr
  refine ⟨g, by simpa only [Metric.mem_ball, dist_comm] using hgdist, ?_⟩
  intro i j hij
  by_contra hne
  have hg' : g ∈ Good (i, j) := mem_iInter₂.mp hg (i, j) (Finset.mem_univ _)
  simp [Good, hne, hij] at hg'


/-- An open halfspace meets a set exactly when its supporting value exceeds the cut. -/
theorem supportValue_closure_gt_iff {A : Set E} (hA : IsCompact (closure A))
    (hne : A.Nonempty) (f : E →L[ℝ] ℝ) (b : ℝ) :
    b < supportValue (closure A) f ↔ ∃ x ∈ A, b < f x := by
  obtain ⟨p, hp, he, hle⟩ := supportValue_attained hA (hne.mono subset_closure) f
  constructor
  · intro hb
    by_contra hn
    have hsub : A ⊆ {x | f x ≤ b} := by
      intro x hx
      exact le_of_not_gt fun h => hn ⟨x, hx, h⟩
    have hclosed : IsClosed {x | f x ≤ b} := isClosed_le f.continuous continuous_const
    have hpb : f p ≤ b := (closure_minimal hsub hclosed) hp
    exact (he ▸ hpb).not_gt hb
  · rintro ⟨x, hx, hb⟩
    exact hb.trans_le (hle _ (subset_closure hx))


/-- A small perturbation in operator norm is uniformly small on the compact core. -/
theorem uniform_operator_perturbation_on_compact {C : Set E} (hC : IsCompact C)
    (f : E →L[ℝ] ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ r > 0, ∀ g ∈ Metric.ball f r, ∀ x ∈ C, |g x - f x| < ε := by
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall (0 : E)
  let M : ℝ := max R 0 + 1
  have hM : 0 < M := by dsimp [M]; linarith [le_max_right R (0 : ℝ)]
  refine ⟨ε / M, div_pos he hM, ?_⟩
  intro g hg x hx
  have hb : ‖x‖ ≤ M := by
    have hb' : ‖x‖ ≤ R := by simpa using Metric.mem_closedBall.mp (hR hx)
    dsimp [M]
    linarith [le_max_left R (0 : ℝ)]
  have hg' : ‖g - f‖ < ε / M := by simpa only [Metric.mem_ball, dist_eq_norm] using hg
  calc
    |g x - f x| = ‖(g - f) x‖ := by rw [sub_apply, Real.norm_eq_abs]
    _ ≤ ‖g - f‖ * ‖x‖ := (g - f).le_opNorm x
    _ ≤ ‖g - f‖ * M := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ < ε := (lt_div_iff₀ hM).mp hg'


/-- Isolate one lowest support value while retaining the terminal halfspace on the core. -/
theorem guarded_first_support_cut {ι : Type*} [Fintype ι] [Nonempty ι]
    (C : Set E) (A : ι → Set E) (f : E →L[ℝ] ℝ) (b μ : ℝ)
    (hC : IsCompact C) (hc : ∀ i, IsCompact (A i))
    (hv : ∀ i, Convex ℝ (A i)) (hn : ∀ i, (A i).Nonempty)
    (hd : Pairwise fun i j => Disjoint (A i) (A j))
    (hsub : ∀ i, A i ⊆ C) (hμ : 0 < μ) (hmargin : ∀ i x, x ∈ A i → f x ≤ b - μ) :
    ∃ (g : E →L[ℝ] ℝ) (j : ι),
      (∀ x ∈ C, b < f x → supportValue (A j) g < g x) ∧
      ∀ i, i ≠ j → supportValue (A j) g < supportValue (A i) g := by
  classical
  have hε : 0 < μ / 3 := by linarith
  obtain ⟨r, hr, hpert⟩ := uniform_operator_perturbation_on_compact hC f hε
  obtain ⟨g, hg, hinj⟩ := pairwise_supportValues_in_ball A hc hv hn hd f hr
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ (fun i => supportValue (A i) g)
    Finset.univ_nonempty
  obtain ⟨p, hp, hpg, _⟩ := supportValue_attained (hc j) (hn j) g
  refine ⟨g, j, ?_, ?_⟩
  · intro x hx hfx
    have hx' := (abs_lt.mp (hpert g hg x hx)).1
    have hp' := (abs_lt.mp (hpert g hg p (hsub j hp))).2
    linarith [hmargin j p hp]
  · intro i hi
    exact lt_of_le_of_ne (hj i (Finset.mem_univ i)) (fun h => hi (hinj h).symm)

end LocalHalfspaceSweep

open Set

namespace LocalHalfspaceSweep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem strict_terminal_bound_of_open
    (f : E →L[ℝ] ℝ) (b : ℝ) (hf : f ≠ 0) (O : Set E)
    (hO : IsOpen O) (hb : ∀ x ∈ O, f x ≤ b) :
    ∀ x ∈ O, f x < b := by
  have hi : f '' O ⊆ Iio b := by
    rw [← interior_Iic]
    exact interior_maximal (image_subset_iff.2 hb) (f.isOpenMap_of_ne_zero hf _ hO)
  intro x hx
  exact hi (mem_image_of_mem f hx)

theorem uniform_terminal_margin_of_compact
    (f : E →L[ℝ] ℝ) (b : ℝ) (K : Set E) (hK : IsCompact K)
    (hb : ∀ x ∈ K, f x < b) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ x ∈ K, f x ≤ b - μ := by
  by_cases hne : K.Nonempty
  · obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn hne f.continuous.continuousOn
    refine ⟨b - f y, sub_pos.mpr (hb y hy), ?_⟩
    intro x hx
    have hxy : f x ≤ f y := hmax hx
    linarith
  · exact ⟨1, zero_lt_one, fun x hx => False.elim (hne ⟨x, hx⟩)⟩

theorem uniform_terminal_margin_of_finite_refinement
    {ι : Type*} [Finite ι] (f : E →L[ℝ] ℝ) (b : ℝ) (hf : f ≠ 0)
    (A O : ι → Set E) (hA : ∀ i, IsCompact (A i))
    (hO : ∀ i, IsOpen (O i)) (hsub : ∀ i, A i ⊆ O i)
    (hb : ∀ i x, x ∈ O i → f x ≤ b) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ i x, x ∈ A i → f x ≤ b - μ := by
  obtain ⟨μ, hμ, hbound⟩ := uniform_terminal_margin_of_compact f b (⋃ i, A i)
    (isCompact_iUnion hA) (by
      intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact strict_terminal_bound_of_open f b hf (O i) (hO i) (hb i) x (hsub i hi))
  exact ⟨μ, hμ, fun i x hx => hbound x (mem_iUnion.mpr ⟨i, hx⟩)⟩


end LocalHalfspaceSweep

open Set

namespace LocalHalfspaceSweep

noncomputable def faceCarrier {α : Type*} [Fintype α] (K : Set α) : Finset α := by
  classical
  exact Finset.univ.filter (· ∈ K)

@[simp] theorem mem_faceCarrier {α : Type*} [Fintype α] {K : Set α} {s : α} :
    s ∈ faceCarrier K ↔ s ∈ K := by
  classical
  simp [faceCarrier]

theorem faceCarrier_strict_of_lost {α : Type*} [Fintype α] {K L : Set α}
    (hsub : L ⊆ K) {s : α} (hsK : s ∈ K) (hsL : s ∉ L) :
    faceCarrier L ⊂ faceCarrier K := by
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro x hx
    exact mem_faceCarrier.mpr (hsub (mem_faceCarrier.mp hx))
  · intro h
    apply hsL
    apply mem_faceCarrier.mp
    rw [h]
    exact mem_faceCarrier.mpr hsK

theorem collapse_via_strict_carrier
    {α Rep : Type*} [Fintype α] (nerve : Rep → Set α)
    (step : Set α → Set α → Prop) (target : Set α) (Good : Rep → Prop)
    (advance : ∀ r, Good r → nerve r ≠ target →
      ∃ u, Good u ∧ step (nerve r) (nerve u) ∧
        nerve u ⊆ nerve r ∧ ∃ s ∈ nerve r, s ∉ nerve u)
    (r : Rep) (hr : Good r) :
    Relation.ReflTransGen step (nerve r) target := by
  have main : ∀ c : Finset α, ∀ v : Rep, faceCarrier (nerve v) = c → Good v →
      Relation.ReflTransGen step (nerve v) target := by
    refine Finset.strongInduction ?_
    intro c ih v hc hv
    by_cases he : nerve v = target
    · rw [he]
    · obtain ⟨u, hu, hstep, hsubset, s, hs, hsu⟩ := advance v hv he
      have hlt := faceCarrier_strict_of_lost hsubset hs hsu
      rw [hc] at hlt
      exact Relation.ReflTransGen.head hstep (ih _ hlt u rfl hu)
  exact main _ r rfl hr


end LocalHalfspaceSweep

namespace LocalHalfspaceSweep
open Set
open scoped Topology

theorem choose_first_missing_facet
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (U V : ι → Set E) (C : Set E) (f : E →L[ℝ] ℝ) (b : ℝ)
    (hnorm : f ≠ 0 ∨ 0 < b) (hC : IsCompact C) (hCP : C ⊆ ⋃ i, U i)
    (hoU : ∀ i, IsOpen (U i)) (hoV : ∀ i, IsOpen (V i))
    (hcV : ∀ i, Convex ℝ (V i)) (hV : ∀ i, V i ⊆ interior C)
    (hcl : ∀ i, closure (V i) ⊆ U i)
    (hfull : ∀ s, FaceWitness (interior C) V s ↔ FaceWitness (⋃ i, U i) U s)
    (hterm : ∀ s, FaceWitness (interior C ∩ {x | b < f x}) V s ↔
      FaceWitness ((⋃ i, U i) ∩ {x | b < f x}) U s)
    (hmiss : ∃ s, FaceWitness (⋃ i, U i) U s ∧
      ¬ FaceWitness ((⋃ i, U i) ∩ {x | b < f x}) U s) :
    ∃ (g : E →L[ℝ] ℝ) (t : ℝ) (σ : Finset ι) (p : E),
      Maximal (FaceWitness (⋃ i, U i) U) σ ∧ σ.Nonempty ∧
      g p = t ∧ p ∈ closure (interior C ∩ ⋂ i ∈ σ, V i) ∧
      (∀ i, i ∉ σ → p ∉ closure (V i)) ∧
      (∀ x ∈ C, b < f x → t < g x) ∧
      ¬ FaceWitness (interior C ∩ {x | t < g x}) V σ ∧
      (∀ s, FaceWitness (interior C) V s →
        ¬ FaceWitness (interior C ∩ {x | t < g x}) V s → s ⊆ σ) := by
  classical
  let P := ⋃ i, U i
  let H := {x | b < f x}
  let F := {s : Finset ι // Maximal (FaceWitness P U) s ∧ ¬ FaceWitness (P ∩ H) U s}
  let : Fintype F := Fintype.ofFinite F
  obtain ⟨s₀, hs₀, hms₀⟩ := hmiss
  obtain ⟨j₀, _, hj₀, hmj₀⟩ := exists_missing_facet hs₀ hms₀
  let : Nonempty F := ⟨⟨j₀,hj₀,hmj₀⟩⟩
  have hn (j : F) : j.val.Nonempty := by
    obtain ⟨x, hx, _⟩ := j.property.1.1
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    by_contra! he
    have hsig : FaceWitness P U {i} := by
      refine ⟨x,hx,?_⟩
      intro k hk
      simpa only [Finset.mem_singleton.mp hk] using hi
    have hiSub : j.val ⊆ {i} := by rw [he]; exact Finset.empty_subset _
    have hle := j.property.1.2 hsig hiSub
    have hj := hle (Finset.mem_singleton_self i)
    simp [he] at hj
  let R (j : F) : Set E := ⋂ i : j.val, V i
  let A (j : F) : Set E := closure (R j)
  let O (j : F) : Set E := ⋂ i : j.val, U i
  have ha (j : F) : (R j).Nonempty ∧ R j ⊆ interior C ∧ IsCompact (A j) ∧
      Convex ℝ (A j) ∧ A j ⊆ C ∧ A j ⊆ {x | ∀ i ∈ j.val, x ∈ U i} :=
    compact_refined_facet_section U V C j.val hC hoV hcV hV hcl (hn j)
      ((hfull _).2 j.property.1.1)
  have hao (j : F) : A j ⊆ O j :=
    fun _ hx => mem_iInter.mpr fun i => (ha j).2.2.2.2.2 hx i i.property
  have hOp (j : F) : O j ⊆ P := by
    obtain ⟨i,hi⟩ := hn j
    exact fun _ hx => mem_iUnion.mpr ⟨i, mem_iInter.mp hx ⟨i,hi⟩⟩
  have hdis : Pairwise fun i j => Disjoint (A i) (A j) := by
    intro i j hij
    have hne : i.val ≠ j.val := fun he => hij (Subtype.ext he)
    have hds := distinct_facet_sections_disjoint i.property.1 j.property.1 hne
    rw [Set.disjoint_left] at hds ⊢
    intro x hxi hxj
    exact hds ⟨hCP ((ha i).2.2.2.2.1 hxi), (ha i).2.2.2.2.2 hxi⟩
      ⟨hCP ((ha j).2.2.2.2.1 hxj), (ha j).2.2.2.2.2 hxj⟩
  have hm : ∃ μ : ℝ, 0 < μ ∧ ∀ i x, x ∈ A i → f x ≤ b - μ := by
    rcases hnorm with hf | hb
    · apply uniform_terminal_margin_of_finite_refinement f b hf A O
        (fun i => (ha i).2.2.1) (fun i => isOpen_iInter_of_finite fun k => hoU k) hao
      intro i x hx
      apply le_of_not_gt
      intro hfx
      exact i.property.2 ⟨x, ⟨hOp i hx,hfx⟩, fun k hk => mem_iInter.mp hx ⟨k,hk⟩⟩
    · by_cases hf : f = 0
      · exact ⟨b,hb,fun i x hx => by simp [hf]⟩
      · refine uniform_terminal_margin_of_finite_refinement f b hf A O
          (fun i => (ha i).2.2.1) (fun i => isOpen_iInter_of_finite fun k => hoU k) hao ?_
        intro i x hx
        apply le_of_not_gt
        intro hfx
        exact i.property.2 ⟨x, ⟨hOp i hx,hfx⟩, fun k hk => mem_iInter.mp hx ⟨k,hk⟩⟩
  obtain ⟨μ,hμ,hmargin⟩ := hm
  obtain ⟨g,j,hguard,horder⟩ := guarded_first_support_cut C A f b μ hC
    (fun i => (ha i).2.2.1) (fun i => (ha i).2.2.2.1)
    (fun i => (ha i).1.mono subset_closure) hdis (fun i => (ha i).2.2.2.2.1) hμ hmargin
  let t := supportValue (A j) g
  obtain ⟨p,hp,hpg,hmax⟩ := supportValue_attained (ha j).2.2.1
    ((ha j).1.mono subset_closure) g
  have hRsub : R j ⊆ interior C ∩ ⋂ i ∈ j.val, V i := fun _ hx =>
    ⟨(ha j).2.1 hx, mem_iInter.mpr fun i => mem_iInter.mpr fun hi =>
      mem_iInter.mp hx ⟨i,hi⟩⟩
  have hp' : p ∈ closure (interior C ∩ ⋂ i ∈ j.val, V i) := closure_mono hRsub hp
  refine ⟨g,t,j.val,p,j.property.1,hn j,hpg,hp',?_,hguard,?_,?_⟩
  · intro i hi hpi
    have hI : FaceWitness P U (insert i j.val) := by
      refine ⟨p,hCP ((ha j).2.2.2.2.1 hp),?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hcl k hpi
      · exact (ha j).2.2.2.2.2 hp k hk
    exact hi (j.property.1.2 hI (Finset.subset_insert _ _) (Finset.mem_insert_self _ _))
  · rintro ⟨x,hx,hxv⟩
    exact (hmax x (subset_closure (mem_iInter.mpr fun i => hxv i i.property))).not_gt hx.2
  · intro s hs hlose
    have hmₛ : ¬ FaceWitness (P ∩ H) U s := by
      intro h
      obtain ⟨x,hx,hxv⟩ := (hterm s).2 h
      exact hlose ⟨x,⟨hx.1,hguard x (interior_subset hx.1) hx.2⟩,hxv⟩
    obtain ⟨k,hsk,hk,hmk⟩ := exists_missing_facet ((hfull s).1 hs) hmₛ
    let i : F := ⟨k,hk,hmk⟩
    by_cases he : i = j
    · have hkj : k = j.val := congrArg Subtype.val he
      exact hkj ▸ hsk
    · obtain ⟨x,hx,hg⟩ := (supportValue_closure_gt_iff (ha i).2.2.1 (ha i).1 g t).1
        (horder i he)
      exact False.elim (hlose ⟨x,⟨(ha i).2.1 hx,hg⟩,
        fun l hl => mem_iInter.mp hx ⟨l,hsk hl⟩⟩)

end LocalHalfspaceSweep

namespace LocalHalfspaceSweep
open Set

theorem strict_halfspace_advance
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [Fintype ι]
    (U : ι → Set E) (f : E →L[ℝ] ℝ) (b : ℝ)
    (hnorm : f ≠ 0 ∨ 0 < b)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ i, Convex ℝ (U i)) (hcv : Convex ℝ (⋃ i, U i))
    (hmiss : ∃ s, FaceWitness (⋃ i, U i) U s ∧
      ¬ FaceWitness ((⋃ i, U i) ∩ {x | b < f x}) U s) :
    ∃ (W : ι → Set E) (τ σ : Finset ι),
      (∀ i, IsOpen (W i)) ∧ (∀ i, Convex ℝ (W i)) ∧ Convex ℝ (⋃ i, W i) ∧
      FaceWitness (⋃ i, U i) U τ ∧ τ ⊂ σ ∧
      Maximal (FaceWitness (⋃ i, U i) U) σ ∧
      (∀ γ, Maximal (FaceWitness (⋃ i, U i) U) γ → τ ⊆ γ → γ = σ) ∧
      (∀ γ, FaceWitness (⋃ i, W i) W γ ↔ FaceWitness (⋃ i, U i) U γ ∧ ¬ τ ⊆ γ) ∧
      (∀ γ, FaceWitness ((⋃ i, W i) ∩ {x | b < f x}) W γ ↔
        FaceWitness ((⋃ i, U i) ∩ {x | b < f x}) U γ) := by
  classical
  let P := ⋃ i, U i
  let H := {x | b < f x}
  let T : Bool → Set E := fun a => if a then P ∩ H else P
  have hT (a : Bool) : T a ⊆ P := by
    cases a
    · exact Subset.rfl
    · exact inter_subset_left
  obtain ⟨C,V,hC,hcC,hCP,hV,hunion,htag⟩ := finite_tagged_nerve_refinement U T ho hc hcv hT
  let D := interior C
  have hDP : D ⊆ P := interior_subset.trans hCP
  have hun : (⋃ i, V i) = D := hunion
  have hsub (i : ι) : V i ⊆ D := fun _ hx => hun ▸ mem_iUnion.mpr ⟨i,hx⟩
  have hf : ∀ γ, FaceWitness D V γ ↔ FaceWitness P U γ := by
    intro γ
    have h := htag false γ
    change FaceWitness (D ∩ P) V γ ↔ FaceWitness P U γ at h
    rwa [inter_eq_left.mpr hDP] at h
  have ht : ∀ γ, FaceWitness (D ∩ H) V γ ↔ FaceWitness (P ∩ H) U γ := by
    intro γ
    have h := htag true γ
    change FaceWitness (D ∩ (P ∩ H)) V γ ↔ FaceWitness (P ∩ H) U γ at h
    rwa [← inter_assoc, inter_eq_left.mpr hDP] at h
  obtain ⟨g,t,σ,p,hσ,hne,hgp,hp,hout,hguard,hlost,hbelow⟩ :=
    choose_first_missing_facet U V C f b hnorm hC hCP ho (fun i => (hV i).1)
      (fun i => (hV i).2.1) hsub (fun i => (hV i).2.2.2) hf ht hmiss
  let J := {x | t < g x}
  have hco (x : E) (hx : x ∈ D) : ∃ i, x ∈ V i := mem_iUnion.mp (hunion.symm ▸ hx)
  obtain ⟨s,hss,hsl⟩ := some_proper_face_lost D V σ g t p isOpen_interior
    hcC.interior (fun i => (hV i).1) (fun i => (hV i).2.1) hco hne hgp hp hout hlost
  let L := (Finset.univ : Finset (Finset ι)).filter
    (fun γ => γ ⊆ s ∧ ¬ FaceWitness (D ∩ J) V γ)
  have hLs : s ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subset.rfl, hsl⟩
  obtain ⟨τ,hτ,minτ⟩ := Finset.exists_min_image L (fun γ => γ.card) ⟨s,hLs⟩
  have hτs := ((Finset.mem_filter.mp hτ).2).1
  have hτl := ((Finset.mem_filter.mp hτ).2).2
  have hτσ : τ ⊂ σ := lt_of_le_of_lt hτs hss
  have hτf : FaceWitness P U τ := faceWitness_downward hσ.1 hτσ.le
  have hsmall (γ : Finset ι) (hγ : γ ⊂ τ) : FaceWitness (D ∩ J) V γ := by
    by_contra hg
    have hgL : γ ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hγ.le.trans hτs,hg⟩
    exact (Finset.card_lt_card hγ).not_ge (minτ γ hgL)
  have huniq (γ : Finset ι) (hγ : Maximal (FaceWitness P U) γ) (hsub : τ ⊆ γ) : γ = σ := by
    have hg : ¬ FaceWitness (D ∩ J) V γ := fun h => hτl (faceWitness_downward h hsub)
    have hgs := hbelow γ ((hf γ).2 hγ.1) hg
    exact Finset.Subset.antisymm hgs (hγ.2 hσ.1 hgs)
  have hvu (i : ι) : V i ⊆ U i := fun _ hx => (hV i).2.2.2 (subset_closure hx)
  let A := switchedCover U V τ
  let W (i : ι) := A i ∩ (D ∩ J)
  have hW : (⋃ i, W i) = D ∩ J :=
    switched_restriction_covers U V D J τ hvu (fun x hx => mem_iUnion.mpr (hco x hx))
  have hOJ : IsOpen (D ∩ J) := isOpen_interior.inter (isOpen_lt continuous_const g.continuous)
  have hCJ : Convex ℝ (D ∩ J) := hcC.interior.inter (convex_halfSpace_gt g.toLinearMap.isLinear t)
  have hrestrict {B : Set E} (hB : B ⊆ D ∩ J) (γ : Finset ι) :
      FaceWitness B W γ ↔ FaceWitness B A γ := by
    constructor
    · rintro ⟨x,hx,hw⟩
      exact ⟨x,hx,fun i hi => (hw i hi).1⟩
    · rintro ⟨x,hx,ha⟩
      exact ⟨x,hx,fun i hi => ⟨ha i hi,hB hx⟩⟩
  refine ⟨W,τ,σ,?_,?_,hW.symm ▸ hCJ,hτf,hτσ,hσ,huniq,?_,?_⟩
  · intro i
    have hoa : IsOpen (A i) := by
      by_cases hi : i ∈ τ
      · simpa [A,switchedCover,hi] using (hV i).1
      · simpa [A,switchedCover,hi] using ho i
    exact hoa.inter hOJ
  · intro i
    have hca : Convex ℝ (A i) := by
      by_cases hi : i ∈ τ
      · simpa [A,switchedCover,hi] using (hV i).2.1
      · simpa [A,switchedCover,hi] using hc i
    exact hca.inter hCJ
  · intro γ
    rw [hW, hrestrict Subset.rfl]
    exact restore_nerve_deletes_exactly_cofaces U V P D τ σ g t p ho
      (fun i => (hV i).1) (fun i => (hV i).2.1) (fun i => (hV i).2.2.2) isOpen_interior
      hcC.interior hDP hp hgp hτl hsmall (fun s h hs => hbelow s ((hf s).2 h) hs) γ
  · intro γ
    rw [hW, hrestrict inter_subset_left]
    exact guarded_terminal_nerve U V P D H J τ γ hvu hDP
      (fun x hx => hguard x (interior_subset hx.1) hx.2) (ht γ).2

end LocalHalfspaceSweep

namespace LocalHalfspaceSweep
open Set

def FaceSetStep {ι : Type*} (K L : Set (Finset ι)) : Prop :=
  ∃ (τ σ : Finset ι),
    τ ∈ K ∧ τ ⊂ σ ∧ Maximal (· ∈ K) σ ∧
    (∀ γ, Maximal (· ∈ K) γ → τ ⊆ γ → γ = σ) ∧
    ∀ γ, γ ∈ L ↔ γ ∈ K ∧ ¬ τ ⊆ γ

theorem strict_halfspace_collapse_normalized
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [Fintype ι]
    (U : ι → Set E) (f : E →L[ℝ] ℝ) (b : ℝ)
    (hnorm : f ≠ 0 ∨ 0 < b)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ i, Convex ℝ (U i)) (hcv : Convex ℝ (⋃ i, U i)) :
    Relation.ReflTransGen FaceSetStep {s | FaceWitness (⋃ i, U i) U s}
      {s | FaceWitness ((⋃ i, U i) ∩ {x | b < f x}) U s} := by
  classical
  let H := {x | b < f x}
  let nerve (V : ι → Set E) : Set (Finset ι) := {s | FaceWitness (⋃ i, V i) V s}
  let terminal (V : ι → Set E) : Set (Finset ι) := {s | FaceWitness ((⋃ i, V i) ∩ H) V s}
  let Good (V : ι → Set E) : Prop :=
    (∀ i, IsOpen (V i)) ∧ (∀ i, Convex ℝ (V i)) ∧ Convex ℝ (⋃ i, V i) ∧ terminal V = terminal U
  apply collapse_via_strict_carrier nerve FaceSetStep (terminal U) Good ?_ U
    ⟨ho,hc,hcv,rfl⟩
  intro V hgood hdiff
  have hdiff' : nerve V ≠ terminal V := by rwa [hgood.2.2.2]
  have hmiss : ∃ s, s ∈ nerve V ∧ s ∉ terminal V := by
    by_contra! h
    apply hdiff'
    refine Subset.antisymm h ?_
    rintro s ⟨x,hx,hxV⟩
    exact ⟨x,hx.1,hxV⟩
  obtain ⟨W,τ,σ,hoW,hcW,hcvW,hτ,hτσ,hσ,hu,he,ht⟩ :=
    strict_halfspace_advance V f b hnorm hgood.1 hgood.2.1 hgood.2.2.1 hmiss
  have hterm : terminal W = terminal V := Set.ext ht
  refine ⟨W,⟨hoW,hcW,hcvW,hterm.trans hgood.2.2.2⟩,
    ⟨τ,σ,hτ,hτσ,hσ,hu,he⟩,fun s hs => ((he s).1 hs).1,τ,hτ,?_⟩
  exact fun h => ((he τ).1 h).2 Subset.rfl

theorem convex_union_collapse_to_void
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [Fintype ι]
    (U : ι → Set E)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ i, Convex ℝ (U i)) (hcv : Convex ℝ (⋃ i, U i)) :
    Relation.ReflTransGen FaceSetStep {s | FaceWitness (⋃ i, U i) U s} ∅ := by
  have hnone : {x : E | 1 < (0 : E →L[ℝ] ℝ) x} = ∅ := by ext x; simp
  have htarget : {s | FaceWitness ((⋃ i, U i) ∩ (∅ : Set E)) U s} = ∅ := by
    ext s
    simp [FaceWitness]
  simpa only [hnone, htarget] using
    strict_halfspace_collapse_normalized U 0 1 (Or.inr zero_lt_one) ho hc hcv

theorem strict_halfspace_collapse
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [Fintype ι]
    (U : ι → Set E) (f : E →L[ℝ] ℝ) (b : ℝ)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ i, Convex ℝ (U i)) (hcv : Convex ℝ (⋃ i, U i)) :
    Relation.ReflTransGen FaceSetStep {s | FaceWitness (⋃ i, U i) U s}
      {s | FaceWitness ((⋃ i, U i) ∩ {x | b < f x}) U s} := by
  by_cases hnorm : f ≠ 0 ∨ 0 < b
  · exact strict_halfspace_collapse_normalized U f b hnorm ho hc hcv
  · have hz : f = 0 := by by_contra h; exact hnorm (Or.inl h)
    by_cases hb : b < 0
    · have hall : {x : E | b < f x} = univ := by ext x; simp [hz,hb]
      rw [hall, inter_univ]
    · have hnone : {x : E | b < f x} = ∅ := by ext x; simp [hz,hb]
      have htarget : {s | FaceWitness ((⋃ i, U i) ∩ (∅ : Set E)) U s} = ∅ := by
        ext s
        simp [FaceWitness]
      simpa only [hnone,htarget] using convex_union_collapse_to_void U ho hc hcv

end LocalHalfspaceSweep

namespace LocalHalfspaceSweep
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

def faceDual (K : Set (Finset α)) : Set (Finset α) := {a | aᶜ ∉ K}

theorem face_compl_le_compl {a b : Finset α} : aᶜ ⊆ bᶜ ↔ b ⊆ a := by
  classical
  constructor
  · intro h i hib
    by_contra hia
    have hic : i ∈ aᶜ := by simpa using hia
    have hnc : i ∉ b := by simpa using h hic
    exact hnc hib
  · intro h i hic
    simp only [Finset.mem_compl] at hic ⊢
    exact fun hib => hic (h hib)

end LocalHalfspaceSweep

namespace LocalHalfspaceSweep
open Set

theorem faceDual_simplicial {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Set (Finset ι)} (hK : ∀ a ∈ K, ∀ b ⊆ a, b ∈ K) :
    ∀ a ∈ faceDual K, ∀ b ⊆ a, b ∈ faceDual K := by
  intro a ha b hba hb
  exact ha (hK _ hb _ (face_compl_le_compl.mpr hba))

theorem faceDual_step_reverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K L : Set (Finset ι)} (hK : ∀ a ∈ K, ∀ b ⊆ a, b ∈ K)
    (h : FaceSetStep K L) :
    FaceSetStep (faceDual L) (faceDual K) ∧ ∀ a ∈ L, ∀ b ⊆ a, b ∈ L := by
  classical
  obtain ⟨τ,σ,_,hτσ,hσ,hu,hL⟩ := h
  have hLs (a : Finset ι) (ha : a ∈ L) (b : Finset ι) (hba : b ⊆ a) : b ∈ L := by
    obtain ⟨haK,hn⟩ := (hL a).mp ha
    exact (hL b).mpr ⟨hK a haK b hba,fun hsub => hn (hsub.trans hba)⟩
  have hσc : σᶜ ∈ faceDual L := by
    change (σᶜ)ᶜ ∉ L
    simpa only [compl_compl] using (fun hz : σ ∈ L => ((hL σ).mp hz).2 hτσ.le)
  have hτc : τᶜ ∈ faceDual L := by
    change (τᶜ)ᶜ ∉ L
    simpa only [compl_compl] using (fun hz : τ ∈ L => ((hL τ).mp hz).2 Finset.Subset.rfl)
  have hub (x : Finset ι) (hx : x ∈ faceDual L) (hsx : σᶜ ⊆ x) : x ⊆ τᶜ := by
    have hxK : xᶜ ∈ K := hK σ hσ.1 xᶜ (by
      apply (face_compl_le_compl (a := σ) (b := xᶜ)).mp
      simpa only [compl_compl] using hsx)
    have htx : τ ⊆ xᶜ := by
      by_contra hxτ
      exact hx ((hL _).mpr ⟨hxK,hxτ⟩)
    simpa only [compl_compl] using (face_compl_le_compl.mpr htx)
  have hst : σᶜ ⊂ τᶜ := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨face_compl_le_compl.mpr hτσ.le,?_⟩
    intro he
    apply hτσ.ne
    simpa only [compl_compl] using congrArg (fun a : Finset ι => aᶜ) he.symm
  have hfacet : Maximal (· ∈ faceDual L) τᶜ :=
    ⟨hτc,fun _ hx hn => hub _ hx (hst.le.trans hn)⟩
  refine ⟨⟨σᶜ,τᶜ,hσc,hst,hfacet,?_,?_⟩,hLs⟩
  · intro x hx hsub
    have hxτ := hub x hx.1 hsub
    exact Finset.Subset.antisymm hxτ (hx.2 hτc hxτ)
  · intro x
    constructor
    · intro hx
      refine ⟨fun h => hx ((hL _).mp h).1,?_⟩
      intro hsx
      exact hx (hK σ hσ.1 xᶜ (by
        apply (face_compl_le_compl (a := σ) (b := xᶜ)).mp
        simpa only [compl_compl] using hsx))
    · rintro ⟨hxL,hxσ⟩ hxK
      have ht : τ ⊆ xᶜ := by
        by_contra hn
        exact hxL ((hL _).mpr ⟨hxK,hn⟩)
      obtain ⟨f,hxf,hfm⟩ := (Set.toFinite K).exists_le_maximal hxK
      have hfσ : f = σ := hu f hfm (ht.trans hxf)
      apply hxσ
      have hxle : xᶜ ⊆ σ := hfσ ▸ hxf
      simpa only [compl_compl] using face_compl_le_compl.mpr hxle

theorem faceDual_trace_reverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K L : Set (Finset ι)} (h : Relation.ReflTransGen FaceSetStep K L) :
    (∀ a ∈ K, ∀ b ⊆ a, b ∈ K) →
    Relation.ReflTransGen FaceSetStep (faceDual L) (faceDual K) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _ => .refl
  | head hs _ ih =>
    intro hK
    obtain ⟨hs',hmid⟩ := faceDual_step_reverse hK hs
    exact (ih hmid).tail hs'

end LocalHalfspaceSweep

open Set
namespace LocalHalfspaceSweep

def distanceLift {E : Type*} [MetricSpace E] (D A : Set E) : Set (E × ℝ) :=
  {z | z.1 ∈ D ∧ z.1 ∈ Metric.thickening z.2 A}

theorem distanceLift_open {E : Type*} [MetricSpace E] {D A : Set E}
    (hD : IsOpen D) : IsOpen (distanceLift D A) := by
  by_cases hA : A.Nonempty
  · have he : distanceLift D A = {z : E × ℝ | z.1 ∈ D ∧ Metric.infDist z.1 A < z.2} := by
      ext z
      exact and_congr_right (fun _ => Metric.mem_thickening_iff_infDist_lt hA)
    rw [he]
    exact (hD.preimage continuous_fst).inter
      (isOpen_lt ((Metric.continuous_infDist_pt A).comp continuous_fst) continuous_snd)
  · have h := Set.not_nonempty_iff_eq_empty.mp hA
    have he : distanceLift D A = ∅ := by
      ext z
      simp [distanceLift,h]
    rw [he]
    exact isOpen_empty

theorem distanceLift_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D A : Set E} (hD : Convex ℝ D) (hA : Convex ℝ A) :
    Convex ℝ (distanceLift D A) := by
  rintro x ⟨hxD,hxA⟩ y ⟨hyD,hyA⟩ r s hr hs hrs
  obtain ⟨a,ha,hxa⟩ := Metric.mem_thickening_iff.mp hxA
  obtain ⟨b,hb,hyb⟩ := Metric.mem_thickening_iff.mp hyA
  change r • x.1+s • y.1 ∈ D ∧ (r • x.1+s • y.1) ∈ Metric.thickening (r*x.2+s*y.2) A
  refine ⟨hD hxD hyD hr hs hrs,Metric.mem_thickening_iff.mpr
    ⟨r • a+s • b,hA ha hb hr hs hrs,?_⟩⟩
  have hsub : r • x.1 + s • y.1 - (r • a + s • b) = r • (x.1-a) + s • (y.1-b) := by
    rw [smul_sub,smul_sub]
    abel
  rw [dist_eq_norm,hsub]
  apply (norm_add_le _ _).trans_lt
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hr,Real.norm_of_nonneg hs]
  rw [dist_eq_norm] at hxa hyb
  by_cases hpos : 0 < r
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxa hpos) (mul_le_mul_of_nonneg_left hyb.le hs)
  · have hpos' : 0 < s := by linarith
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hxa.le hr) (mul_lt_mul_of_pos_left hyb hpos')

theorem distanceLift_iUnion {E ι : Type*} [MetricSpace E] (D : Set E) (A : ι → Set E) :
    (⋃ i, distanceLift D (A i)) = distanceLift D (⋃ i, A i) := by
  ext z
  constructor
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    obtain ⟨y,hy,ht⟩ := Metric.mem_thickening_iff.mp hi.2
    exact ⟨hi.1,Metric.mem_thickening_iff.mpr ⟨y,mem_iUnion.mpr ⟨i,hy⟩,ht⟩⟩
  · rintro ⟨hD, h⟩
    obtain ⟨y,hy,ht⟩ := Metric.mem_thickening_iff.mp h
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨i,hD,Metric.mem_thickening_iff.mpr ⟨y,hi,ht⟩⟩

theorem compact_positive_gap_for_nonface
    {E ι : Type*} [MetricSpace E] (C : Set E) (A : ι → Set E) (s : Finset ι)
    (hC : IsCompact C) (hcne : C.Nonempty)
    (hcl : ∀ i ∈ s, IsClosed (A i)) (hn : ∀ i ∈ s, (A i).Nonempty)
    (hmiss : ¬ ∃ x ∈ C, ∀ i ∈ s, x ∈ A i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ C, ¬ ∀ i ∈ s, x ∈ Metric.thickening ε (A i) := by
  classical
  let G (x : E) : ℝ := ∑ i ∈ s, Metric.infDist x (A i)
  have hG : Continuous G := continuous_finsetSum _ fun i _ => Metric.continuous_infDist_pt (A i)
  have hpos (x : E) (hx : x ∈ C) : 0 < G x := by
    have hbad : ∃ i ∈ s, x ∉ A i := by
      by_contra! h
      exact hmiss ⟨x,hx,h⟩
    obtain ⟨i,hi,hnm⟩ := hbad
    have hgt : 0 < Metric.infDist x (A i) := ((hcl i hi).notMem_iff_infDist_pos (hn i hi)).1 hnm
    exact hgt.trans_le (Finset.single_le_sum (fun _ _ => Metric.infDist_nonneg) hi)
  obtain ⟨y,hy,hmin⟩ := hC.exists_isMinOn hcne hG.continuousOn
  let ε : ℝ := G y / ((s.card : ℝ) + 1)
  have hden : 0 < (s.card : ℝ)+1 := by positivity
  have hε : 0 < ε := div_pos (hpos y hy) hden
  refine ⟨ε,hε,?_⟩
  intro x hx hAll
  have hle : G x ≤ (s.card : ℝ) * ε := by
    calc
      G x ≤ ∑ _i ∈ s, ε := Finset.sum_le_sum fun i hi =>
        ((Metric.mem_thickening_iff_infDist_lt (hn i hi)).1 (hAll i hi)).le
      _ = (s.card : ℝ) * ε := by simp
  have hlo : G y ≤ G x := hmin hx
  have heq : ε * ((s.card : ℝ) + 1) = G y := div_mul_cancel₀ _ hden.ne'
  nlinarith

end LocalHalfspaceSweep

namespace LocalHalfspaceSweep
open Set

theorem finite_positive_lower {ι : Type*} [Fintype ι] (g : ι → ℝ)
    (hg : ∀ i, 0 < g i) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ i, ε ≤ g i := by
  classical
  have hl (s : Finset ι) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ i ∈ s, ε ≤ g i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,le_rfl,fun i hi => (Finset.notMem_empty i hi).elim⟩
    | insert i s _ ih =>
      obtain ⟨r,hr,hr₁,hrs⟩ := ih
      refine ⟨min r (g i),lt_min hr (hg i),(min_le_left _ _).trans hr₁,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hm
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hrs j hm)
  obtain ⟨ε,hε,hε₁,hall⟩ := hl Finset.univ
  exact ⟨ε,hε,hε₁,fun i => hall i (Finset.mem_univ _)⟩

theorem trace_from_full_of_compact_family
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [Fintype ι] [Nonempty ι]
    (A : ι → Set E) (D B : Set E)
    (hDA : ∀ i, A i ⊆ D) (hDB : D ⊆ B) (hD : D.Nonempty)
    (hDo : IsOpen D) (hDc : Convex ℝ D) (hB : IsCompact B)
    (hAc : ∀ i, Convex ℝ (A i)) (hAcl : ∀ i, IsClosed (A i))
    (hAu : Convex ℝ (⋃ i, A i)) :
    Relation.ReflTransGen FaceSetStep (univ : Set (Finset ι))
      {s | FaceWitness (⋃ i, A i) A s} := by
  classical
  let P := ⋃ i, A i
  obtain ⟨R,hBR⟩ := hB.isBounded.subset_ball (0 : E)
  let M : ℝ := max 1 (2*R)
  have hM : 1 ≤ M := le_max_left _ _
  have hbound (x y : E) (hx : x ∈ B) (hy : y ∈ B) : dist x y < M := by
    have h₁ := Metric.mem_ball.mp (hBR hx)
    have h₂ : dist (0 : E) y < R := by rw [dist_comm]; exact Metric.mem_ball.mp (hBR hy)
    exact (dist_triangle x 0 y).trans_lt ((by linarith : dist x 0 + dist 0 y < 2*R).trans_le
      (le_max_right 1 (2*R)))
  have hgap (s : Finset ι) : ∃ ε : ℝ, 0 < ε ∧
      (s.Nonempty → (∀ i ∈ s, (A i).Nonempty) → ¬ FaceWitness P A s →
        ∀ x ∈ B, ¬ ∀ i ∈ s, x ∈ Metric.thickening ε (A i)) := by
    by_cases h : s.Nonempty ∧ (∀ i ∈ s, (A i).Nonempty) ∧ ¬ FaceWitness P A s
    · obtain ⟨i,hi⟩ := h.1
      have hmiss : ¬ ∃ x ∈ B, ∀ i ∈ s, x ∈ A i := by
        rintro ⟨x,_,hx⟩
        exact h.2.2 ⟨x,mem_iUnion.mpr ⟨i,hx i hi⟩,hx⟩
      obtain ⟨ε,hε,hh⟩ := compact_positive_gap_for_nonface B A s hB
        (hD.mono hDB) (fun i _ => hAcl i) h.2.1 hmiss
      exact ⟨ε,hε,fun _ _ _ => hh⟩
    · exact ⟨1,zero_lt_one,fun hn ha hm => (h ⟨hn,ha,hm⟩).elim⟩
  choose eps heps hsep using hgap
  obtain ⟨ε,hε,hε₁,hsmall⟩ := finite_positive_lower eps heps
  let Cap : Set (E × ℝ) := {z | z.1 ∈ D ∧ M < z.2}
  let W (i : ι) : Set (E × ℝ) := if (A i).Nonempty then distanceLift D (A i) else Cap
  have hoCap : IsOpen Cap := (hDo.preimage continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
  have hcCap : Convex ℝ Cap := by
    rintro x ⟨hx,htx⟩ y ⟨hy,hty⟩ r s hr hs hrs
    change r • x.1+s • y.1 ∈ D ∧ M < r*x.2+s*y.2
    refine ⟨hDc hx hy hr hs hrs,?_⟩
    have hm : r*M+s*M = M := by rw [← add_mul,hrs,one_mul]
    rw [← hm]
    by_cases hp : 0 < r
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left htx hp) (mul_le_mul_of_nonneg_left hty.le hs)
    · have hp' : 0 < s := by linarith
      exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left htx.le hr) (mul_lt_mul_of_pos_left hty hp')
  have hcap (i : ι) (hne : (A i).Nonempty) : Cap ⊆ distanceLift D (A i) := by
    obtain ⟨a,ha⟩ := hne
    intro z hz
    exact ⟨hz.1,Metric.mem_thickening_iff.mpr
      ⟨a,ha,(hbound _ _ (hDB hz.1) (hDB (hDA i ha))).trans hz.2⟩⟩
  have hoW (i : ι) : IsOpen (W i) := by
    by_cases hi : (A i).Nonempty
    · simpa [W,hi] using distanceLift_open (A := A i) hDo
    · simpa [W,hi] using hoCap
  have hcW (i : ι) : Convex ℝ (W i) := by
    by_cases hi : (A i).Nonempty
    · simpa [W,hi] using distanceLift_convex hDc (hAc i)
    · simpa [W,hi] using hcCap
  have hcUnion : Convex ℝ (⋃ i, W i) := by
    by_cases hp : P.Nonempty
    · obtain ⟨a,ha⟩ := hp
      obtain ⟨i,hi⟩ := mem_iUnion.mp ha
      have he : (⋃ j, W j) = ⋃ j, distanceLift D (A j) := by
        ext z
        constructor
        · intro hz
          obtain ⟨j,hj⟩ := mem_iUnion.mp hz
          by_cases hnj : (A j).Nonempty
          · exact mem_iUnion.mpr ⟨j,by simpa [W,hnj] using hj⟩
          · exact mem_iUnion.mpr ⟨i,hcap i ⟨a,hi⟩ (by simpa [W,hnj] using hj)⟩
        · intro hz
          obtain ⟨j,hj⟩ := mem_iUnion.mp hz
          obtain ⟨y,hy,_⟩ := Metric.mem_thickening_iff.mp hj.2
          have hnj : (A j).Nonempty := ⟨y,hy⟩
          exact mem_iUnion.mpr ⟨j,by simpa [W,hnj] using hj⟩
      rw [he,distanceLift_iUnion]
      exact distanceLift_convex hDc hAu
    · have hn (i : ι) : ¬ (A i).Nonempty := by
        rintro ⟨a,ha⟩
        exact hp ⟨a,mem_iUnion.mpr ⟨i,ha⟩⟩
      have he (i : ι) : W i = Cap := if_neg (hn i)
      simpa only [he, iUnion_const] using hcCap
  let f : (E × ℝ) →L[ℝ] ℝ := -(ContinuousLinearMap.snd ℝ E ℝ)
  have hlo : {z : E × ℝ | -ε < f z} = {z | z.2 < ε} := by
    ext z
    change -ε < -z.2 ↔ z.2 < ε
    constructor <;> intro h <;> linarith
  have hfull : {s | FaceWitness (⋃ i, W i) W s} = univ := by
    obtain ⟨a,ha⟩ := hD
    let z : E × ℝ := (a,M+1)
    have hz : z ∈ Cap := ⟨ha,by change M < M+1; linarith⟩
    have hall (i : ι) : z ∈ W i := by
      by_cases hi : (A i).Nonempty
      · simpa [W,hi] using hcap i hi hz
      · simpa [W,hi] using hz
    ext s
    exact ⟨fun _ => mem_univ _,fun _ => ⟨z,mem_iUnion.mpr ⟨Classical.arbitrary ι,hall _⟩,
      fun i _ => hall i⟩⟩
  have hlow : {s | FaceWitness ((⋃ i, W i) ∩ {z : E × ℝ | z.2 < ε}) W s} =
      {s | FaceWitness P A s} := by
    ext s
    change FaceWitness ((⋃ i, W i) ∩ {z : E × ℝ | z.2 < ε}) W s ↔ FaceWitness P A s
    constructor
    · rintro ⟨z,⟨hu,ht⟩,hz⟩
      have aux (i : ι) (hi : z ∈ W i) : (A i).Nonempty ∧
          z.1 ∈ D ∧ z.1 ∈ Metric.thickening z.2 (A i) := by
        by_cases hni : (A i).Nonempty
        · exact ⟨hni,by simpa [W,hni,distanceLift] using hi⟩
        · have hh : z ∈ Cap := by simpa [W,hni] using hi
          exact (hh.2.not_gt ((ht.trans_le hε₁).trans_le hM)).elim
      obtain ⟨j,hj⟩ := mem_iUnion.mp hu
      by_cases hs : s.Nonempty
      · by_contra hmiss
        exact hsep s hs (fun i hi => (aux i (hz i hi)).1) hmiss z.1
          (hDB (aux j hj).2.1) (fun i hi =>
          Metric.thickening_mono ((ht.le.trans (hsmall s))) _ ((aux i (hz i hi)).2.2))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
        obtain ⟨a,ha⟩ := (aux j hj).1
        exact ⟨a,mem_iUnion.mpr ⟨j,ha⟩,fun i hi => (Finset.notMem_empty i hi).elim⟩
    · rintro ⟨x,hx,hxs⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      have hxD := hDA i hi
      let z : E × ℝ := (x,ε / 2)
      have aux (j : ι) (hj : x ∈ A j) : z ∈ W j := by
        have hne : (A j).Nonempty := ⟨x,hj⟩
        have h : z ∈ distanceLift D (A j) := ⟨hxD,Metric.mem_thickening_iff.mpr
          ⟨x,hj,by change dist x x < ε/2; rw [dist_self]; linarith⟩⟩
        simpa [W,hne] using h
      exact ⟨z,⟨mem_iUnion.mpr ⟨i,aux i hi⟩,by change ε/2 < ε; linarith⟩,
        fun j hj => aux j (hxs j hj)⟩
  have trace := strict_halfspace_collapse W f (-ε) hoW hcW hcUnion
  rwa [hlo,hfull,hlow] at trace

end LocalHalfspaceSweep

namespace LocalHalfspaceSweep
open Set

theorem trace_from_full_of_convex_cover
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [Fintype ι] [Nonempty ι]
    (U : ι → Set E) (ho : ∀ i, IsOpen (U i)) (hc : ∀ i, Convex ℝ (U i))
    (hcv : Convex ℝ (⋃ i, U i)) :
    Relation.ReflTransGen FaceSetStep (univ : Set (Finset ι))
      {s | FaceWitness (⋃ i, U i) U s} := by
  classical
  let P := ⋃ i, U i
  let T : Unit → Set E := fun _ => P
  obtain ⟨C,V,hC,hcC,_,hV,hCU,hw⟩ := finite_tagged_nerve_refinement U T ho hc hcv
    (fun _ => Subset.rfl)
  let A : ι → Set E := fun i => closure (V i)
  have hAC (i : ι) : A i ⊆ C := by
    apply closure_minimal _ hC.isClosed
    intro x hx
    apply interior_subset
    rw [← hCU]
    exact mem_iUnion.mpr ⟨i,hx⟩
  have hAc (i : ι) : Convex ℝ (A i) := ((hV i).2.1).closure
  have hAcl (i : ι) : IsClosed (A i) := isClosed_closure
  have hAu : Convex ℝ (⋃ i, A i) := by
    change Convex ℝ (⋃ i, closure (V i))
    rw [← closure_iUnion_of_finite, hCU]
    exact hcC.interior.closure
  have he : {s | FaceWitness (⋃ i, A i) A s} = {s | FaceWitness P U s} := by
    ext s
    change FaceWitness (⋃ i, A i) A s ↔ FaceWitness P U s
    constructor
    · rintro ⟨x,hx,hxs⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact ⟨x,mem_iUnion.mpr ⟨i,(hV i).2.2.2 hi⟩, fun j hj => (hV j).2.2.2 (hxs j hj)⟩
    · intro hs
      obtain ⟨x,hx,hxs⟩ := (hw () s).2 hs
      have hxV : x ∈ ⋃ i, V i := hCU.symm ▸ hx.1
      obtain ⟨i,hi⟩ := mem_iUnion.mp hxV
      exact ⟨x,mem_iUnion.mpr ⟨i,subset_closure hi⟩,fun j hj => subset_closure (hxs j hj)⟩
  obtain ⟨r,hr⟩ := hC.isBounded.subset_ball (0 : E)
  let R := max 1 r
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have ht := trace_from_full_of_compact_family A (Metric.ball 0 R) (Metric.closedBall 0 R)
    (fun i => (hAC i).trans (hr.trans (Metric.ball_subset_ball (le_max_right _ _))))
    Metric.ball_subset_closedBall ⟨0,Metric.mem_ball_self hR⟩ Metric.isOpen_ball
    (convex_ball _ _) (isCompact_closedBall _ _) hAc hAcl hAu
  rwa [he] at ht

end LocalHalfspaceSweep

namespace LocalHalfspaceSweep
open Set
open MindUploadOpen.ConvexCodes MindUploadOpen.SparseDimensions
open MindUploadOpen.SimplicialLift MindUploadOpen.ConvexUnionGap
open MindUploadOpen.AlexanderUnion

theorem official_nerve_eq_faceWitness
    {n d : ℕ} (U : Fin n → Set (Space d)) (hc : Convex ℝ (⋃ i, U i)) :
    nerveOf U = {s | FaceWitness (⋃ i, U i) U s} := by
  classical
  ext s
  change (commonIntersection U s).Nonempty ↔ FaceWitness (⋃ i, U i) U s
  by_cases he : s = ∅
  · subst s
    rw [commonIntersection, if_pos rfl, hc.convexHull_eq]
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨x,hx,fun i hi => (Finset.notMem_empty i hi).elim⟩
    · rintro ⟨x,hx,_⟩
      exact ⟨x,hx⟩
  · rw [commonIntersection, if_neg he]
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr he
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨x,mem_iUnion.mpr ⟨i,hx i hi⟩,hx⟩
    · rintro ⟨x,_,hx⟩
      exact ⟨x,hx⟩

theorem official_facet_iff_maximal
    {n : ℕ} {K : Code n} {σ : Finset (Fin n)} :
    Facet K σ ↔ Maximal (· ∈ K) σ := by
  constructor
  · intro h
    exact ⟨h.1, fun γ hγ hsub => (h.2 γ hγ hsub) ▸ Subset.rfl⟩
  · intro h
    exact ⟨h.1, fun γ hγ hsub => Finset.Subset.antisymm (h.2 hγ hsub) hsub⟩

theorem official_step_of_faceSetStep
    {n : ℕ} {K L : Code n} (hK : IsSimplicial K) (h : FaceSetStep K L) :
    ElementaryCollapse K L ∧ IsSimplicial L := by
  obtain ⟨τ,σ,hτ,hτσ,hσ,honly,hL⟩ := h
  have hfree : FreeFace K τ := by
    refine ⟨hτ,?_,⟨σ,⟨official_facet_iff_maximal.mpr hσ,hτσ.le⟩,?_⟩⟩
    · intro ht
      exact hτσ.ne ((ht.2 σ hσ.1 hτσ.le).symm)
    · intro γ hγ
      exact honly γ (official_facet_iff_maximal.mp hγ.1) hγ.2
  refine ⟨⟨hK,τ,hfree,Set.ext hL⟩,?_⟩
  intro s hs t hts
  obtain ⟨hsK,hsfree⟩ := (hL s).1 hs
  exact (hL t).2 ⟨hK s hsK t hts,fun h => hsfree (h.trans hts)⟩

theorem official_trace_of_faceSetTrace
    {n : ℕ} {K L : Code n} (h : Relation.ReflTransGen FaceSetStep K L) :
    IsSimplicial K → Collapses K L := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _ => .refl
  | head hstep _ ih =>
      intro hs
      obtain ⟨he,hs'⟩ := official_step_of_faceSetStep hs hstep
      exact Relation.ReflTransGen.head he (ih hs')

end LocalHalfspaceSweep

open Set
open MindUploadOpen.ConvexCodes
open MindUploadOpen.SimplicialLift
open MindUploadOpen.ConvexUnionGap
open MindUploadOpen.AlexanderUnion

theorem solution
    (n : ℕ) (hn : 1 ≤ n) (K : Code n) (hK : IsSimplicial K)
    (hU : ConvexUnionRepresentable K) : Collapsible (alexanderDual K) := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩⟩
  obtain ⟨d,U,hU,hcv,hnerve⟩ := hU
  have hfull : {t | LocalHalfspaceSweep.FaceWitness (⋃ i, U i) U t} = K :=
    (LocalHalfspaceSweep.official_nerve_eq_faceWitness U hcv).symm.trans hnerve
  have trace := LocalHalfspaceSweep.trace_from_full_of_convex_cover U
    (fun i => (hU i).1) (fun i => (hU i).2) hcv
  rw [hfull] at trace
  have rev := LocalHalfspaceSweep.faceDual_trace_reverse trace (by
    intro a _ b _
    exact mem_univ _)
  have hEmpty : LocalHalfspaceSweep.faceDual (univ : Code n) = ∅ := by
    ext s
    simp [LocalHalfspaceSweep.faceDual]
  rw [hEmpty] at rev
  have he : LocalHalfspaceSweep.faceDual K = alexanderDual K := by
    ext s
    simp [LocalHalfspaceSweep.faceDual,alexanderDual,Finset.compl_eq_univ_sdiff]
  rw [← he]
  exact LocalHalfspaceSweep.official_trace_of_faceSetTrace rev
    (LocalHalfspaceSweep.faceDual_simplicial hK)


-- Prove2me | solution 1 for SimpleOmega94.incidence_space_from_euclidean
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T10:37:57.052631+00:00
-- url     : https://prove2.me/submissions/b7975d7a-559a-4bc0-a198-c14864669d19

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace
import Theorems.hex_5b.hex_6a.Thm_SimpleOmega94_squared_midpoint_consequences
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

open Filter Topology BigOperators
open scoped Classical Matrix

namespace SimpleOmega94.IncidenceSpace

/-! ## Section 1: Nonemptiness of point sets and Part 1 (closed midpoint-closed subsets) -/

private lemma pg_point_nonempty (Fq : Type) [Field Fq] (ℓ : ℕ) (hℓ : 3 ≤ ℓ) :
    Nonempty { W : Submodule Fq (Fin ℓ → Fq) // Module.finrank Fq W = 1 } := by
  let v : Fin ℓ → Fq := Pi.single ⟨0, by omega⟩ (1 : Fq)
  have hv : v ≠ 0 := by
    intro h
    have h0 : v ⟨0, by omega⟩ = 0 := congrFun h ⟨0, by omega⟩
    simp [v] at h0
  exact ⟨⟨Fq ∙ v, finrank_span_singleton hv⟩⟩

private lemma subtype_squaredMidpointSpace {X : Type} [MetricSpace X] [SquaredMidpointSpace X]
    {C : Set X} (hC_cl : IsClosed C)
    (hC_mid : ∀ u ∈ C, ∀ v ∈ C, SquaredMidpointSpace.seg u v (1 / 2) ∈ C) :
    ∃ instS : SquaredMidpointSpace C,
      ∀ (u v : C) (s : ℝ), 0 ≤ s → s ≤ 1 →
        (@SquaredMidpointSpace.seg C _ instS u v s).1 =
          SquaredMidpointSpace.seg u.1 v.1 s := by
  have hC_seg := (squared_midpoint_consequences.1 X).2.2.2.2.2.2.2 C hC_cl hC_mid
  have : CompleteSpace C := hC_cl.completeSpace_coe
  let segC : C → C → ℝ → C := fun u v s =>
    if hs : 0 ≤ s ∧ s ≤ 1 then ⟨SquaredMidpointSpace.seg u.1 v.1 s, hC_seg u.1 u.2 v.1 v.2 s hs.1 hs.2⟩
    else u
  have hsegC_val : ∀ (u v : C) (s : ℝ), 0 ≤ s → s ≤ 1 →
      (segC u v s).1 = SquaredMidpointSpace.seg u.1 v.1 s := by
    intro u v s hs0 hs1
    simp [segC, hs0, hs1]
  refine ⟨{
    complete := inferInstance
    seg := segC
    seg_dist_left := fun u v t ht0 ht1 => by
      change dist u.1 (segC u v t).1 = t * dist u.1 v.1
      rw [hsegC_val u v t ht0 ht1]
      exact SquaredMidpointSpace.seg_dist_left u.1 v.1 t ht0 ht1
    seg_dist_right := fun u v t ht0 ht1 => by
      change dist (segC u v t).1 v.1 = (1 - t) * dist u.1 v.1
      rw [hsegC_val u v t ht0 ht1]
      exact SquaredMidpointSpace.seg_dist_right u.1 v.1 t ht0 ht1
    squared_midpoint := fun u v z => by
      change dist z.1 (segC u v (1 / 2)).1 ^ 2 ≤
        (1 / 2) * dist z.1 u.1 ^ 2 + (1 / 2) * dist z.1 v.1 ^ 2 - (1 / 4) * dist u.1 v.1 ^ 2
      rw [hsegC_val u v (1 / 2) (by norm_num) (by norm_num)]
      exact SquaredMidpointSpace.squared_midpoint u.1 v.1 z.1
  }, hsegC_val⟩

private lemma incidenceEnergyBound_subtype {q : ℕ} {X : Type} [MetricSpace X]
    [SquaredMidpointSpace X] {C : Set X} (hC_ne : C.Nonempty) (hC_cl : IsClosed C)
    (hC_mid : ∀ u ∈ C, ∀ v ∈ C, SquaredMidpointSpace.seg u v (1 / 2) ∈ C)
    (instS : SquaredMidpointSpace C)
    {P L : Type} [Fintype P] [Fintype L] [Nonempty P]
    (inc : P → L → Prop) [DecidableRel inc]
    (px : P → C) (ly : L → C)
    (hX : IncidenceEnergyBound q X inc (fun p => (px p).1) (fun l => (ly l).1)) :
    @IncidenceEnergyBound q C _ instS P L _ _ inc _ px ly := by
  intro o ho
  have hC_seg := (squared_midpoint_consequences.1 X).2.2.2.2.2.2.2 C hC_cl hC_mid
  have hP_pos : (0 : ℝ) < (Fintype.card P : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := P)
  have hP_ne : (Fintype.card P : ℝ) ≠ 0 := ne_of_gt hP_pos
  -- Global uniform barycenter `b` of `fun p => (px p).1` in `X`
  let w : P → ℝ := fun _ => (1 : ℝ) / (Fintype.card P : ℝ)
  have hw_nn : ∀ p : P, 0 ≤ w p := fun _ => div_nonneg zero_le_one (le_of_lt hP_pos)
  have hw_sum : ∑ p : P, w p = 1 := by
    simp [w, Finset.sum_const, nsmul_eq_mul, hP_ne]
  obtain ⟨b, ⟨_, hb_var⟩, _⟩ := (squared_midpoint_consequences.2.1 X).2.1
    Set.univ ⟨o.1, Set.mem_univ _⟩ isClosed_univ (fun _ _ _ _ _ _ _ => Set.mem_univ _)
    w (fun p => (px p).1) hw_nn hw_sum
  -- Nearest-point projection `b'` of `b` onto `C`
  obtain ⟨b', ⟨hb'_mem, hb'_proj⟩, _⟩ := (squared_midpoint_consequences.2.1 X).2.2.2
    C hC_ne hC_cl hC_seg b
  -- Show `b = b'`, hence `b ∈ C`
  have hsum_proj : (Fintype.card P : ℝ) * dist b b' ^ 2 +
      ∑ p : P, dist b' (px p).1 ^ 2 ≤ ∑ p : P, dist b (px p).1 ^ 2 := by
    have h1 : ∑ p : P, (dist b b' ^ 2 + dist b' (px p).1 ^ 2) ≤
        ∑ p : P, dist b (px p).1 ^ 2 :=
      Finset.sum_le_sum fun p _ => hb'_proj (px p).1 (px p).2
    simpa [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] using h1
  have hb_le_b' : ∑ p : P, dist b (px p).1 ^ 2 ≤ ∑ p : P, dist b' (px p).1 ^ 2 := by
    have hvar := hb_var b' (Set.mem_univ _)
    have hvar' : (∑ p : P, dist b (px p).1 ^ 2) / (Fintype.card P : ℝ) ≤
        (∑ p : P, dist b' (px p).1 ^ 2) / (Fintype.card P : ℝ) := by
      have hsq : 0 ≤ dist b' b ^ 2 := sq_nonneg _
      have hmul_b : ∑ p : P, w p * dist b (px p).1 ^ 2 =
          (∑ p : P, dist b (px p).1 ^ 2) / (Fintype.card P : ℝ) := by
        simp only [w, ← Finset.mul_sum]; ring
      have hmul_b' : ∑ p : P, w p * dist b' (px p).1 ^ 2 =
          (∑ p : P, dist b' (px p).1 ^ 2) / (Fintype.card P : ℝ) := by
        simp only [w, ← Finset.mul_sum]; ring
      linarith
    exact (div_le_div_iff_of_pos_right hP_pos).mp hvar'
  have hdb_eq : dist b b' = 0 := by
    have hle : (Fintype.card P : ℝ) * dist b b' ^ 2 ≤ 0 := by linarith
    have hsq : dist b b' ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hP_pos
    exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  have hb_mem : b ∈ C := by
    rwa [dist_eq_zero.mp hdb_eq]
  -- Show `o.1 = b` using variance inequality of `b` and optimality of `o` on `C`
  have ho_le_b : ∑ p : P, dist o.1 (px p).1 ^ 2 ≤ ∑ p : P, dist b (px p).1 ^ 2 :=
    ho ⟨b, hb_mem⟩
  have ho_eq_b : o.1 = b := by
    have hvar := hb_var o.1 (Set.mem_univ _)
    have hmul_b : ∑ p : P, w p * dist b (px p).1 ^ 2 =
        (∑ p : P, dist b (px p).1 ^ 2) / (Fintype.card P : ℝ) := by
      simp only [w, ← Finset.mul_sum]; ring
    have hmul_o : ∑ p : P, w p * dist o.1 (px p).1 ^ 2 =
        (∑ p : P, dist o.1 (px p).1 ^ 2) / (Fintype.card P : ℝ) := by
      simp only [w, ← Finset.mul_sum]; ring
    have hdiv : (∑ p : P, dist o.1 (px p).1 ^ 2) / (Fintype.card P : ℝ) ≤
        (∑ p : P, dist b (px p).1 ^ 2) / (Fintype.card P : ℝ) :=
      div_le_div_of_nonneg_right ho_le_b (le_of_lt hP_pos)
    have hsq : dist o.1 b ^ 2 ≤ 0 := by linarith
    exact dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  -- Hence `o.1` is a global minimizer over `X`
  have ho_global : ∀ z : X, ∑ p : P, dist o.1 (px p).1 ^ 2 ≤ ∑ p : P, dist z (px p).1 ^ 2 := by
    intro z
    rw [ho_eq_b]
    have hvar := hb_var z (Set.mem_univ _)
    have hmul_b : ∑ p : P, w p * dist b (px p).1 ^ 2 =
        (∑ p : P, dist b (px p).1 ^ 2) / (Fintype.card P : ℝ) := by
      simp only [w, ← Finset.mul_sum]; ring
    have hmul_z : ∑ p : P, w p * dist z (px p).1 ^ 2 =
        (∑ p : P, dist z (px p).1 ^ 2) / (Fintype.card P : ℝ) := by
      simp only [w, ← Finset.mul_sum]; ring
    have hsq : 0 ≤ dist z b ^ 2 := sq_nonneg _
    have hdiv : (∑ p : P, dist b (px p).1 ^ 2) / (Fintype.card P : ℝ) ≤
        (∑ p : P, dist z (px p).1 ^ 2) / (Fintype.card P : ℝ) := by linarith
    exact (div_le_div_iff_of_pos_right hP_pos).mp hdiv
  exact hX o.1 ho_global

private lemma closure_subset (Fq : Type) [Field Fq] [Fintype Fq]
    (X : Type) [MetricSpace X] [SquaredMidpointSpace X]
    (hX : IsIncidenceSpace Fq X)
    (C : Set X) (hC_ne : C.Nonempty) (hC_cl : IsClosed C)
    (hC_mid : ∀ u ∈ C, ∀ v ∈ C, SquaredMidpointSpace.seg u v (1 / 2) ∈ C) :
    ∃ instS : SquaredMidpointSpace C,
      (∀ (u v : C) (s : ℝ), 0 ≤ s → s ≤ 1 →
        (@SquaredMidpointSpace.seg C _ instS u v s).1 =
          SquaredMidpointSpace.seg u.1 v.1 s) ∧
      @IsIncidenceSpace Fq _ _ C _ instS := by
  obtain ⟨instS, hseg⟩ := subtype_squaredMidpointSpace hC_cl hC_mid
  refine ⟨instS, hseg, ?_, ?_⟩
  · intro ℓ hℓ P L px ly
    have : Finite (Submodule Fq (Fin ℓ → Fq)) :=
      Finite.of_injective (SetLike.coe : Submodule Fq (Fin ℓ → Fq) → Set (Fin ℓ → Fq))
        SetLike.coe_injective
    let : Fintype P := Fintype.ofFinite P
    let : Fintype L := Fintype.ofFinite L
    have := pg_point_nonempty Fq ℓ hℓ
    exact incidenceEnergyBound_subtype hC_ne hC_cl hC_mid instS _ px ly
      (hX.1 ℓ hℓ (fun p => (px p).1) (fun l => (ly l).1))
  · intro R hR FQ _ _ _ hfin P L inc px ly
    have : Nonempty (FQ × FQ) := ⟨(0, 0)⟩
    exact incidenceEnergyBound_subtype hC_ne hC_cl hC_mid instS _ px ly
      (hX.2 R hR FQ hfin (fun p => (px p).1) (fun l => (ly l).1))

/-! ## Section 2: Part 2 (finite weighted `ℓ₂`-products) -/

private lemma incidenceEnergyBound_product {q : ℕ}
    {ι : Type} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (X : ι → Type) [∀ i, MetricSpace (X i)] [∀ i, SquaredMidpointSpace (X i)]
    (instM : MetricSpace (∀ i, X i)) (instS : @SquaredMidpointSpace (∀ i, X i) instM)
    (hdist : ∀ f g : ∀ i, X i,
      @dist _ instM.toDist f g ^ 2 = ∑ i, w i * dist (f i) (g i) ^ 2)
    {P L : Type} [Fintype P] [Fintype L]
    (inc : P → L → Prop) [DecidableRel inc]
    (px : P → ∀ i, X i) (ly : L → ∀ i, X i)
    (hX : ∀ i, IncidenceEnergyBound q (X i) inc (fun p => px p i) (fun l => ly l i)) :
    @IncidenceEnergyBound q (∀ i, X i) instM instS P L _ _ inc _ px ly := by
  intro o ho
  -- Coordinatewise optimality of `o i`
  have ho_coord : ∀ (i₀ : ι) (z₀ : X i₀),
      ∑ p : P, dist (o i₀) (px p i₀) ^ 2 ≤ ∑ p : P, dist z₀ (px p i₀) ^ 2 := by
    intro i₀ z₀
    have hupd := ho (Function.update o i₀ z₀)
    have hL : ∑ p : P, @dist _ instM.toDist o (px p) ^ 2 =
        ∑ i : ι, w i * ∑ p : P, dist (o i) (px p i) ^ 2 := by
      simp_rw [hdist, Finset.mul_sum]
      exact Finset.sum_comm
    have hR : ∑ p : P, @dist _ instM.toDist (Function.update o i₀ z₀) (px p) ^ 2 =
        ∑ i : ι, w i * ∑ p : P, dist (Function.update o i₀ z₀ i) (px p i) ^ 2 := by
      simp_rw [hdist, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hL, hR] at hupd
    have hsplitL := Finset.add_sum_erase Finset.univ
      (fun i : ι => w i * ∑ p : P, dist (o i) (px p i) ^ 2) (Finset.mem_univ i₀)
    have hsplitR := Finset.add_sum_erase Finset.univ
      (fun i : ι => w i * ∑ p : P, dist (Function.update o i₀ z₀ i) (px p i) ^ 2)
      (Finset.mem_univ i₀)
    have herase : ∑ i ∈ Finset.univ.erase i₀,
        w i * ∑ p : P, dist (Function.update o i₀ z₀ i) (px p i) ^ 2 =
        ∑ i ∈ Finset.univ.erase i₀, w i * ∑ p : P, dist (o i) (px p i) ^ 2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      simp [Function.update_of_ne hne]
    rw [← hsplitL, ← hsplitR, herase, Function.update_self] at hupd
    have hmul : w i₀ * ∑ p : P, dist (o i₀) (px p i₀) ^ 2 ≤
        w i₀ * ∑ p : P, dist z₀ (px p i₀) ^ 2 := by linarith
    exact le_of_mul_le_mul_left hmul (hw i₀)
  -- Express `A`, `B`, `e` as weighted sums over `i : ι`
  let M : ℝ := ((Finset.univ.filter fun pl : P × L => inc pl.1 pl.2).card : ℝ)
  let A_i : ι → ℝ := fun i => (∑ p : P, dist (o i) (px p i) ^ 2) / (Fintype.card P : ℝ)
  let B_i : ι → ℝ := fun i => (∑ l : L, dist (o i) (ly l i) ^ 2) / (Fintype.card L : ℝ)
  let e_i : ι → ℝ := fun i =>
    (∑ pl ∈ Finset.univ.filter fun pl : P × L => inc pl.1 pl.2,
      dist (px pl.1 i) (ly pl.2 i) ^ 2) / M
  have hA : (∑ p : P, @dist _ instM.toDist o (px p) ^ 2) / (Fintype.card P : ℝ) =
      ∑ i : ι, w i * A_i i := by
    calc (∑ p : P, @dist _ instM.toDist o (px p) ^ 2) / (Fintype.card P : ℝ)
        = (∑ p : P, ∑ i : ι, w i * dist (o i) (px p i) ^ 2) / (Fintype.card P : ℝ) := by
          simp_rw [hdist]
      _ = (∑ i : ι, w i * ∑ p : P, dist (o i) (px p i) ^ 2) / (Fintype.card P : ℝ) := by
          rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
      _ = ∑ i : ι, w i * A_i i := by
          rw [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_; dsimp only [A_i]; ring
  have hB : (∑ l : L, @dist _ instM.toDist o (ly l) ^ 2) / (Fintype.card L : ℝ) =
      ∑ i : ι, w i * B_i i := by
    calc (∑ l : L, @dist _ instM.toDist o (ly l) ^ 2) / (Fintype.card L : ℝ)
        = (∑ l : L, ∑ i : ι, w i * dist (o i) (ly l i) ^ 2) / (Fintype.card L : ℝ) := by
          simp_rw [hdist]
      _ = (∑ i : ι, w i * ∑ l : L, dist (o i) (ly l i) ^ 2) / (Fintype.card L : ℝ) := by
          rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
      _ = ∑ i : ι, w i * B_i i := by
          rw [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_; dsimp only [B_i]; ring
  have he : (∑ pl ∈ Finset.univ.filter fun pl : P × L => inc pl.1 pl.2,
      @dist _ instM.toDist (px pl.1) (ly pl.2) ^ 2) / M =
      ∑ i : ι, w i * e_i i := by
    calc (∑ pl ∈ Finset.univ.filter fun pl : P × L => inc pl.1 pl.2,
            @dist _ instM.toDist (px pl.1) (ly pl.2) ^ 2) / M
        = (∑ pl ∈ Finset.univ.filter fun pl : P × L => inc pl.1 pl.2,
            ∑ i : ι, w i * dist (px pl.1 i) (ly pl.2 i) ^ 2) / M := by
          simp_rw [hdist]
      _ = (∑ i : ι, w i * ∑ pl ∈ Finset.univ.filter fun pl : P × L => inc pl.1 pl.2,
            dist (px pl.1 i) (ly pl.2 i) ^ 2) / M := by
          rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
      _ = ∑ i : ι, w i * e_i i := by
          rw [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_; dsimp only [e_i]; ring
  change (1 - (q : ℝ) ^ (-(1 / 2 : ℝ))) *
      ((∑ p : P, @dist _ instM.toDist o (px p) ^ 2) / (Fintype.card P : ℝ) +
       (∑ l : L, @dist _ instM.toDist o (ly l) ^ 2) / (Fintype.card L : ℝ)) ≤
    (∑ pl ∈ Finset.univ.filter fun pl : P × L => inc pl.1 pl.2,
      @dist _ instM.toDist (px pl.1) (ly pl.2) ^ 2) / M
  rw [hA, hB, he, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := hX i (o i) (ho_coord i)
  have hi' : (1 - (q : ℝ) ^ (-(1 / 2 : ℝ))) * (A_i i + B_i i) ≤ e_i i := hi
  calc (1 - (q : ℝ) ^ (-(1 / 2 : ℝ))) * (w i * A_i i + w i * B_i i)
      = w i * ((1 - (q : ℝ) ^ (-(1 / 2 : ℝ))) * (A_i i + B_i i)) := by ring
    _ ≤ w i * e_i i := mul_le_mul_of_nonneg_left hi' (le_of_lt (hw i))

private lemma closure_product (Fq : Type) [Field Fq] [Fintype Fq]
    (ι : Type) [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (X : ι → Type) [∀ i, MetricSpace (X i)] [∀ i, SquaredMidpointSpace (X i)]
    (hX : ∀ i, IsIncidenceSpace Fq (X i))
    (instM : MetricSpace (∀ i, X i)) (instS : @SquaredMidpointSpace (∀ i, X i) instM)
    (hdist : ∀ f g : ∀ i, X i,
      @dist _ instM.toDist f g ^ 2 = ∑ i, w i * dist (f i) (g i) ^ 2) :
    @IsIncidenceSpace Fq _ _ (∀ i, X i) instM instS := by
  refine ⟨?_, ?_⟩
  · intro ℓ hℓ P L px ly
    have : Finite (Submodule Fq (Fin ℓ → Fq)) :=
      Finite.of_injective (SetLike.coe : Submodule Fq (Fin ℓ → Fq) → Set (Fin ℓ → Fq))
        SetLike.coe_injective
    let : Fintype P := Fintype.ofFinite P
    let : Fintype L := Fintype.ofFinite L
    exact incidenceEnergyBound_product w hw X instM instS hdist _ px ly
      (fun i => (hX i).1 ℓ hℓ (fun p => px p i) (fun l => ly l i))
  · intro R hR FQ _ _ _ hfin P L inc px ly
    exact incidenceEnergyBound_product w hw X instM instS hdist _ px ly
      (fun i => (hX i).2 R hR FQ hfin (fun p => px p i) (fun l => ly l i))

/-! ## Section 3: Part 3 (pointed ultralimits) -/

private lemma incidenceEnergyBound_ultralimit {q : ℕ}
    (X : ℕ → Type) [∀ n, MetricSpace (X n)] [∀ n, SquaredMidpointSpace (X n)]
    (p0 : ∀ n, X n) (u : Ultrafilter ℕ)
    (Y : Type) (instM : MetricSpace Y) (instS : @SquaredMidpointSpace Y instM)
    (mk : { x : ∀ n, X n // ∃ M : ℝ, ∀ n, dist (x n) (p0 n) ≤ M } → Y)
    (hsurj : Function.Surjective mk)
    (hdist : ∀ x y : { x : ∀ n, X n // ∃ M : ℝ, ∀ n, dist (x n) (p0 n) ≤ M },
      Tendsto (fun n => dist (x.1 n) (y.1 n)) u (𝓝 (@dist Y instM.toDist (mk x) (mk y))))
    {P L : Type} [Fintype P] [Fintype L] [Nonempty P]
    (inc : P → L → Prop) [DecidableRel inc]
    (px : P → Y) (ly : L → Y)
    (hX : ∀ n (pxn : P → X n) (lyn : L → X n), IncidenceEnergyBound q (X n) inc pxn lyn) :
    @IncidenceEnergyBound q Y instM instS P L _ _ inc _ px ly := by
  let : MetricSpace Y := instM
  intro o ho
  -- Lift `px`, `ly`, `o` along surjective `mk`
  let B := { x : ∀ n, X n // ∃ M : ℝ, ∀ n, dist (x n) (p0 n) ≤ M }
  let pxB : P → B := fun i => (hsurj (px i)).choose
  have hpxB : ∀ i : P, mk (pxB i) = px i := fun i => (hsurj (px i)).choose_spec
  let lyB : L → B := fun l => (hsurj (ly l)).choose
  have hlyB : ∀ l : L, mk (lyB l) = ly l := fun l => (hsurj (ly l)).choose_spec
  obtain ⟨oB, hoB⟩ := hsurj o
  -- Uniform bound `M₀ ≥ 0` on `dist ((pxB i).1 n) (p0 n)`
  let M₀ : ℝ := ∑ i : P, max 0 (pxB i).2.choose
  have hM₀_nn : 0 ≤ M₀ := Finset.sum_nonneg fun i _ => le_max_left _ _
  have hM₀_le : ∀ (i : P) (n : ℕ), dist ((pxB i).1 n) (p0 n) ≤ M₀ := fun i n => by
    have h1 : dist ((pxB i).1 n) (p0 n) ≤ max 0 (pxB i).2.choose :=
      le_trans ((pxB i).2.choose_spec n) (le_max_right _ _)
    exact le_trans h1 (Finset.single_le_sum (fun j _ => le_max_left 0 (pxB j).2.choose)
      (Finset.mem_univ i))
  -- Uniform barycenter `b n` in each `X n`
  have hP_pos : (0 : ℝ) < (Fintype.card P : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := P)
  have hP_ne : (Fintype.card P : ℝ) ≠ 0 := ne_of_gt hP_pos
  let w : P → ℝ := fun _ => (1 : ℝ) / (Fintype.card P : ℝ)
  have hw_nn : ∀ i : P, 0 ≤ w i := fun _ => div_nonneg zero_le_one (le_of_lt hP_pos)
  have hw_sum : ∑ i : P, w i = 1 := by simp [w, Finset.sum_const, nsmul_eq_mul, hP_ne]
  have hb_ex : ∀ n : ℕ, ∃ b : X n, ∀ z : X n,
      (∑ i : P, w i * dist b ((pxB i).1 n) ^ 2) + dist z b ^ 2 ≤
        ∑ i : P, w i * dist z ((pxB i).1 n) ^ 2 := fun n => by
    obtain ⟨b, ⟨_, hvar⟩, _⟩ := (squared_midpoint_consequences.2.1 (X n)).2.1
      Set.univ ⟨p0 n, Set.mem_univ _⟩ isClosed_univ (fun _ _ _ _ _ _ _ => Set.mem_univ _)
      w (fun i => (pxB i).1 n) hw_nn hw_sum
    exact ⟨b, fun z => hvar z (Set.mem_univ _)⟩
  let b : ∀ n, X n := fun n => (hb_ex n).choose
  have hb_var : ∀ (n : ℕ) (z : X n),
      (∑ i : P, w i * dist (b n) ((pxB i).1 n) ^ 2) + dist z (b n) ^ 2 ≤
        ∑ i : P, w i * dist z ((pxB i).1 n) ^ 2 := fun n => (hb_ex n).choose_spec
  -- Boundedness of `b` relative to `p0`
  have hb_bdd : ∃ M : ℝ, ∀ n, dist (b n) (p0 n) ≤ M := by
    refine ⟨M₀, fun n => ?_⟩
    have hvar := hb_var n (p0 n)
    have hsum_nn : 0 ≤ ∑ i : P, w i * dist (b n) ((pxB i).1 n) ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hw_nn i) (sq_nonneg _)
    have hsum_le : ∑ i : P, w i * dist (p0 n) ((pxB i).1 n) ^ 2 ≤ M₀ ^ 2 := by
      calc ∑ i : P, w i * dist (p0 n) ((pxB i).1 n) ^ 2
          ≤ ∑ i : P, w i * M₀ ^ 2 := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw_nn i)
            rw [dist_comm]
            exact pow_le_pow_left₀ dist_nonneg (hM₀_le i n) 2
        _ = (∑ i : P, w i) * M₀ ^ 2 := (Finset.sum_mul _ _ _).symm
        _ = M₀ ^ 2 := by rw [hw_sum, one_mul]
    have hsq : dist (b n) (p0 n) ^ 2 ≤ M₀ ^ 2 := by
      rw [dist_comm]
      linarith
    nlinarith [dist_nonneg (x := b n) (y := p0 n)]
  let bB : B := ⟨b, hb_bdd⟩
  -- Identify `o = mk bB` by passing the variance inequality to the limit along `u`
  have htend_sq : ∀ x y : B,
      Tendsto (fun n => dist (x.1 n) (y.1 n) ^ 2) u (𝓝 (dist (mk x) (mk y) ^ 2)) :=
    fun x y => (hdist x y).pow 2
  have ho_eq_b : o = mk bB := by
    have hL : Tendsto (fun n => (∑ i : P, w i * dist (bB.1 n) ((pxB i).1 n) ^ 2) +
        dist (oB.1 n) (bB.1 n) ^ 2) u
        (𝓝 ((∑ i : P, w i * dist (mk bB) (px i) ^ 2) + dist o (mk bB) ^ 2)) := by
      have h1 : Tendsto (fun n => ∑ i : P, w i * dist (bB.1 n) ((pxB i).1 n) ^ 2) u
          (𝓝 (∑ i : P, w i * dist (mk bB) (px i) ^ 2)) := by
        refine tendsto_finsetSum Finset.univ fun i _ => ?_
        simpa [hpxB i] using (htend_sq bB (pxB i)).const_mul (w i)
      have h2 : Tendsto (fun n => dist (oB.1 n) (bB.1 n) ^ 2) u (𝓝 (dist o (mk bB) ^ 2)) := by
        simpa [hoB] using htend_sq oB bB
      exact h1.add h2
    have hR : Tendsto (fun n => ∑ i : P, w i * dist (oB.1 n) ((pxB i).1 n) ^ 2) u
        (𝓝 (∑ i : P, w i * dist o (px i) ^ 2)) := by
      refine tendsto_finsetSum Finset.univ fun i _ => ?_
      simpa [hoB, hpxB i] using (htend_sq oB (pxB i)).const_mul (w i)
    have hlim : (∑ i : P, w i * dist (mk bB) (px i) ^ 2) + dist o (mk bB) ^ 2 ≤
        ∑ i : P, w i * dist o (px i) ^ 2 :=
      le_of_tendsto_of_tendsto' hL hR fun n => hb_var n (oB.1 n)
    have ho_le := ho (mk bB)
    have hmul_b : ∑ i : P, w i * dist (mk bB) (px i) ^ 2 =
        (∑ i : P, dist (mk bB) (px i) ^ 2) / (Fintype.card P : ℝ) := by
      simp only [w, ← Finset.mul_sum]; ring
    have hmul_o : ∑ i : P, w i * dist o (px i) ^ 2 =
        (∑ i : P, dist o (px i) ^ 2) / (Fintype.card P : ℝ) := by
      simp only [w, ← Finset.mul_sum]; ring
    have hdiv : (∑ i : P, dist o (px i) ^ 2) / (Fintype.card P : ℝ) ≤
        (∑ i : P, dist (mk bB) (px i) ^ 2) / (Fintype.card P : ℝ) :=
      div_le_div_of_nonneg_right ho_le (le_of_lt hP_pos)
    have hsq : dist o (mk bB) ^ 2 ≤ 0 := by linarith
    exact dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  -- Each `b n` minimizes `∑ i : P, dist z ((pxB i).1 n) ^ 2` in `X n`
  have hb_min : ∀ (n : ℕ) (z : X n),
      ∑ i : P, dist (b n) ((pxB i).1 n) ^ 2 ≤ ∑ i : P, dist z ((pxB i).1 n) ^ 2 := by
    intro n z
    have hvar := hb_var n z
    have hmul_b : ∑ i : P, w i * dist (b n) ((pxB i).1 n) ^ 2 =
        (∑ i : P, dist (b n) ((pxB i).1 n) ^ 2) / (Fintype.card P : ℝ) := by
      simp only [w, ← Finset.mul_sum]; ring
    have hmul_z : ∑ i : P, w i * dist z ((pxB i).1 n) ^ 2 =
        (∑ i : P, dist z ((pxB i).1 n) ^ 2) / (Fintype.card P : ℝ) := by
      simp only [w, ← Finset.mul_sum]; ring
    have hsq : 0 ≤ dist z (b n) ^ 2 := sq_nonneg _
    have hdiv : (∑ i : P, dist (b n) ((pxB i).1 n) ^ 2) / (Fintype.card P : ℝ) ≤
        (∑ i : P, dist z ((pxB i).1 n) ^ 2) / (Fintype.card P : ℝ) := by linarith
    exact (div_le_div_iff_of_pos_right hP_pos).mp hdiv
  -- Pass the `n`-th incidence inequality to the limit along `u`
  let M : ℝ := ((Finset.univ.filter fun pl : P × L => inc pl.1 pl.2).card : ℝ)
  let c : ℝ := 1 - (q : ℝ) ^ (-(1 / 2 : ℝ))
  have hA_tend : Tendsto
      (fun n => (∑ i : P, dist (b n) ((pxB i).1 n) ^ 2) / (Fintype.card P : ℝ)) u
      (𝓝 ((∑ i : P, dist o (px i) ^ 2) / (Fintype.card P : ℝ))) := by
    refine (tendsto_finsetSum Finset.univ fun i _ => ?_).div_const _
    simpa [ho_eq_b, hpxB i] using htend_sq bB (pxB i)
  have hB_tend : Tendsto
      (fun n => (∑ l : L, dist (b n) ((lyB l).1 n) ^ 2) / (Fintype.card L : ℝ)) u
      (𝓝 ((∑ l : L, dist o (ly l) ^ 2) / (Fintype.card L : ℝ))) := by
    refine (tendsto_finsetSum Finset.univ fun l _ => ?_).div_const _
    simpa [ho_eq_b, hlyB l] using htend_sq bB (lyB l)
  have he_tend : Tendsto
      (fun n => (∑ pl ∈ Finset.univ.filter fun pl : P × L => inc pl.1 pl.2,
        dist ((pxB pl.1).1 n) ((lyB pl.2).1 n) ^ 2) / M) u
      (𝓝 ((∑ pl ∈ Finset.univ.filter fun pl : P × L => inc pl.1 pl.2,
        dist (px pl.1) (ly pl.2) ^ 2) / M)) := by
    refine (tendsto_finsetSum _ fun pl _ => ?_).div_const _
    simpa [hpxB pl.1, hlyB pl.2] using htend_sq (pxB pl.1) (lyB pl.2)
  exact le_of_tendsto_of_tendsto' ((hA_tend.add hB_tend).const_mul c) he_tend fun n =>
    hX n (fun i => (pxB i).1 n) (fun l => (lyB l).1 n) (b n) (hb_min n)

private lemma closure_ultralimit (Fq : Type) [Field Fq] [Fintype Fq]
    (X : ℕ → Type) [∀ n, MetricSpace (X n)] [∀ n, SquaredMidpointSpace (X n)]
    (hX : ∀ n, IsIncidenceSpace Fq (X n))
    (p0 : ∀ n, X n) (u : Ultrafilter ℕ)
    (Y : Type) (instM : MetricSpace Y) (instS : @SquaredMidpointSpace Y instM)
    (mk : { x : ∀ n, X n // ∃ M : ℝ, ∀ n, dist (x n) (p0 n) ≤ M } → Y)
    (hsurj : Function.Surjective mk)
    (hdist : ∀ x y : { x : ∀ n, X n // ∃ M : ℝ, ∀ n, dist (x n) (p0 n) ≤ M },
      Tendsto (fun n => dist (x.1 n) (y.1 n)) u (𝓝 (@dist Y instM.toDist (mk x) (mk y)))) :
    @IsIncidenceSpace Fq _ _ Y instM instS := by
  refine ⟨?_, ?_⟩
  · intro ℓ hℓ P L px ly
    have : Finite (Submodule Fq (Fin ℓ → Fq)) :=
      Finite.of_injective (SetLike.coe : Submodule Fq (Fin ℓ → Fq) → Set (Fin ℓ → Fq))
        SetLike.coe_injective
    let : Fintype P := Fintype.ofFinite P
    let : Fintype L := Fintype.ofFinite L
    have := pg_point_nonempty Fq ℓ hℓ
    exact incidenceEnergyBound_ultralimit X p0 u Y instM instS mk hsurj hdist _ px ly
      (fun n pxn lyn => (hX n).1 ℓ hℓ pxn lyn)
  · intro R hR FQ _ _ _ hfin P L inc px ly
    have : Nonempty (FQ × FQ) := ⟨(0, 0)⟩
    exact incidenceEnergyBound_ultralimit X p0 u Y instM instS mk hsurj hdist _ px ly
      (fun n pxn lyn => (hX n).2 R hR FQ hfin pxn lyn)

/-! ## Section 4: Directional cluster norm and Cauchy–Schwarz energy step -/

private lemma dirClusterNorm_bddAbove {X : Type} [MetricSpace X] [SquaredMidpointSpace X]
    {α : Type} (o : X) (x : α → X) (C : Finset α) :
    BddAbove { r : ℝ | ∃ y : X, y ≠ o ∧
      r = max 0 (∑ i ∈ C, dirPairing o (x i) y) / dist o y } := by
  refine ⟨∑ i ∈ C, dist o (x i), ?_⟩
  rintro r ⟨y, hy, rfl⟩
  have hdy : 0 < dist o y := dist_pos.mpr hy.symm
  rw [div_le_iff₀ hdy]
  refine max_le (mul_nonneg (Finset.sum_nonneg fun i _ => dist_nonneg) (le_of_lt hdy)) ?_
  calc ∑ i ∈ C, dirPairing o (x i) y
      ≤ ∑ i ∈ C, dist o (x i) * dist o y :=
        Finset.sum_le_sum fun i _ => (squared_midpoint_consequences.2.2.1 X o (x i) y).2.2.2.2.1
    _ = (∑ i ∈ C, dist o (x i)) * dist o y := (Finset.sum_mul _ _ _).symm

private lemma dirClusterNorm_nonneg {X : Type} [MetricSpace X] [SquaredMidpointSpace X]
    {α : Type} (o : X) (x : α → X) (C : Finset α) :
    0 ≤ dirClusterNorm o x C := by
  unfold dirClusterNorm
  by_cases hne : (∃ y : X, y ≠ o)
  · obtain ⟨y, hy⟩ := hne
    have hmem : max 0 (∑ i ∈ C, dirPairing o (x i) y) / dist o y ∈
        { r : ℝ | ∃ y : X, y ≠ o ∧ r = max 0 (∑ i ∈ C, dirPairing o (x i) y) / dist o y } :=
      ⟨y, hy, rfl⟩
    exact le_trans (div_nonneg (le_max_left _ _) dist_nonneg)
      (le_csSup (dirClusterNorm_bddAbove o x C) hmem)
  · have hemp : { r : ℝ | ∃ y : X, y ≠ o ∧
        r = max 0 (∑ i ∈ C, dirPairing o (x i) y) / dist o y } = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨y, hy, _⟩; exact hne ⟨y, hy⟩
    rw [hemp, Real.sSup_empty]

private lemma sum_dist_sq_sub_le_dirClusterNorm {X : Type} [MetricSpace X]
    [SquaredMidpointSpace X] {α : Type} (o : X) (x : α → X) (C : Finset α) (y : X) :
    ∑ i ∈ C, (dist o (x i) ^ 2 + dist o y ^ 2 - dist (x i) y ^ 2) ≤
      2 * dist o y * dirClusterNorm o x C := by
  by_cases hy : y = o
  · subst hy
    simp [dist_comm]
  · have hdy : 0 < dist o y := dist_pos.mpr (Ne.symm hy)
    have hle_K : max 0 (∑ i ∈ C, dirPairing o (x i) y) / dist o y ≤ dirClusterNorm o x C :=
      le_csSup (dirClusterNorm_bddAbove o x C) ⟨y, hy, rfl⟩
    have hsum_pair : ∑ i ∈ C, dirPairing o (x i) y ≤ dist o y * dirClusterNorm o x C := by
      have h1 : max 0 (∑ i ∈ C, dirPairing o (x i) y) ≤ dirClusterNorm o x C * dist o y :=
        (div_le_iff₀ hdy).mp hle_K
      linarith [le_max_right (0 : ℝ) (∑ i ∈ C, dirPairing o (x i) y)]
    have hpt : ∀ i ∈ C,
        dist o (x i) ^ 2 + dist o y ^ 2 - dist (x i) y ^ 2 ≤ 2 * dirPairing o (x i) y := by
      intro i _
      have h := (squared_midpoint_consequences.2.2.1 X o (x i) y).2.2.2.1
      linarith
    calc ∑ i ∈ C, (dist o (x i) ^ 2 + dist o y ^ 2 - dist (x i) y ^ 2)
        ≤ ∑ i ∈ C, (2 * dirPairing o (x i) y) := Finset.sum_le_sum hpt
      _ = 2 * ∑ i ∈ C, dirPairing o (x i) y := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (dist o y * dirClusterNorm o x C) := by linarith
      _ = 2 * dist o y * dirClusterNorm o x C := by ring

private lemma dirClusterNorm_image_eq {X : Type} [MetricSpace X] [SquaredMidpointSpace X]
    {α β : Type} [DecidableEq β] (o : X) (f : α → β) (hf : Function.Injective f)
    (px : α → X) (x : β → X) (hx : ∀ a, x (f a) = px a) (C : Finset α) :
    dirClusterNorm o x (C.image f) = dirClusterNorm o px C := by
  unfold dirClusterNorm
  congr 1; ext r
  constructor <;> rintro ⟨y, hy, rfl⟩ <;> refine ⟨y, hy, ?_⟩
  · rw [Finset.sum_image (fun a _ b _ hab => hf hab)]
    simp_rw [hx]
  · rw [Finset.sum_image (fun a _ b _ hab => hf hab)]
    simp_rw [hx]

/-- Common biregular Cauchy–Schwarz energy bound: given a biregular incidence structure with
degrees `dP, dL` and `(q + 1) * ∑ K_l^2 ≤ dL * M * A`, deduce `(1 - q^{-1/2})(A + B) ≤ e`. -/
private lemma incidenceEnergyBound_of_clusterNorm_sq_bound
    {q : ℕ} (hq : 1 ≤ q) {X : Type} [MetricSpace X] [SquaredMidpointSpace X]
    {P L : Type} [Fintype P] [Fintype L]
    (inc : P → L → Prop) [DecidableRel inc]
    (dP dL : ℕ) (hdL_pos : 0 < dL)
    (hdP : ∀ p : P, (Finset.univ.filter (fun l : L => inc p l)).card = dP)
    (hdL : ∀ l : L, (Finset.univ.filter (fun p : P => inc p l)).card = dL)
    (hM_pos : 0 < (Finset.univ.filter fun pl : P × L => inc pl.1 pl.2).card)
    (px : P → X) (ly : L → X) (o : X)
    (hK : ((q : ℝ) + 1) *
        ∑ l : L, dirClusterNorm o px (Finset.univ.filter (fun p : P => inc p l)) ^ 2 ≤
        (dL : ℝ) *
          ((Finset.univ.filter fun pl : P × L => inc pl.1 pl.2).card : ℝ) *
          ((∑ p : P, dist o (px p) ^ 2) / (Fintype.card P : ℝ))) :
    let M : ℝ := ((Finset.univ.filter fun pl : P × L => inc pl.1 pl.2).card : ℝ)
    let A : ℝ := (∑ p : P, dist o (px p) ^ 2) / (Fintype.card P : ℝ)
    let B : ℝ := (∑ l : L, dist o (ly l) ^ 2) / (Fintype.card L : ℝ)
    let e : ℝ := (∑ pl ∈ Finset.univ.filter fun pl : P × L => inc pl.1 pl.2,
        dist (px pl.1) (ly pl.2) ^ 2) / M
    (1 - (q : ℝ) ^ (-(1 / 2 : ℝ))) * (A + B) ≤ e := by
  intro M A B e
  -- Double counting `M = |P| * dP = |L| * dL`
  have hinc_eq_P : (Finset.univ.filter fun pl : P × L => inc pl.1 pl.2).card =
      Fintype.card P * dP := by
    have h1 : (Finset.univ.filter fun pl : P × L => inc pl.1 pl.2).card =
        ∑ p : P, (Finset.univ.filter fun l : L => inc p l).card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [← Fintype.sum_prod_type']
    rw [h1]
    simp [hdP, Finset.sum_const, smul_eq_mul]
  have hinc_eq_L : (Finset.univ.filter fun pl : P × L => inc pl.1 pl.2).card =
      Fintype.card L * dL := by
    have h1 : (Finset.univ.filter fun pl : P × L => inc pl.1 pl.2).card =
        ∑ l : L, (Finset.univ.filter fun p : P => inc p l).card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [← Fintype.sum_prod_type_right']
    rw [h1]
    simp [hdL, Finset.sum_const, smul_eq_mul]
  have hM_real_pos : (0 : ℝ) < M := by dsimp only [M]; exact_mod_cast hM_pos
  have hM_P : M = (Fintype.card P : ℝ) * (dP : ℝ) := by
    show ((Finset.univ.filter fun pl : P × L => inc pl.1 pl.2).card : ℝ) = _
    rw [hinc_eq_P]; push_cast; rfl
  have hM_L : M = (Fintype.card L : ℝ) * (dL : ℝ) := by
    show ((Finset.univ.filter fun pl : P × L => inc pl.1 pl.2).card : ℝ) = _
    rw [hinc_eq_L]; push_cast; rfl
  have hP_pos : (0 : ℝ) < (Fintype.card P : ℝ) := by
    by_contra h
    push Not at h
    have h0 : (Fintype.card P : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [h0, zero_mul] at hM_P
    linarith
  have hL_pos : (0 : ℝ) < (Fintype.card L : ℝ) := by
    by_contra h
    push Not at h
    have h0 : (Fintype.card L : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [h0, zero_mul] at hM_L
    linarith
  have hdL_real_pos : (0 : ℝ) < (dL : ℝ) := by exact_mod_cast hdL_pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hq)
  -- Express `M * (A + B - e)` as the incidence sum of `r_p^2 + r_l^2 - d(p, l)^2`
  have hsum_P : ∑ l : L, ∑ p ∈ Finset.univ.filter (fun p : P => inc p l), dist o (px p) ^ 2 =
      M * A := by
    have hswap : ∑ l : L, ∑ p ∈ Finset.univ.filter (fun p : P => inc p l), dist o (px p) ^ 2 =
        ∑ p : P, ((Finset.univ.filter fun l : L => inc p l).card : ℝ) * dist o (px p) ^ 2 := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hswap]
    simp_rw [hdP, ← Finset.mul_sum]
    dsimp only [A]
    rw [hM_P]
    field_simp [ne_of_gt hP_pos]
  have hsum_L : ∑ l : L, ∑ p ∈ Finset.univ.filter (fun p : P => inc p l), dist o (ly l) ^ 2 =
      M * B := by
    have h1 : ∑ l : L, ∑ _p ∈ Finset.univ.filter (fun p : P => inc p l), dist o (ly l) ^ 2 =
        (dL : ℝ) * ∑ l : L, dist o (ly l) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul, hdL l]
    rw [h1]
    dsimp only [B]
    rw [hM_L]
    field_simp [ne_of_gt hL_pos]
  have hsum_e : ∑ l : L, ∑ p ∈ Finset.univ.filter (fun p : P => inc p l),
      dist (px p) (ly l) ^ 2 = M * e := by
    have h1 : ∑ l : L, ∑ p ∈ Finset.univ.filter (fun p : P => inc p l),
        dist (px p) (ly l) ^ 2 =
        ∑ pl ∈ Finset.univ.filter (fun pl : P × L => inc pl.1 pl.2),
          dist (px pl.1) (ly pl.2) ^ 2 := by
      simp_rw [Finset.sum_filter]
      rw [← Fintype.sum_prod_type_right']
    rw [h1]
    dsimp only [e]
    field_simp [ne_of_gt hM_real_pos]
  -- Sum the pairing bound over `l : L`
  let K_l : L → ℝ := fun l => dirClusterNorm o px (Finset.univ.filter (fun p : P => inc p l))
  have hM_bound : M * (A + B - e) ≤ 2 * ∑ l : L, dist o (ly l) * K_l l := by
    have hsum : ∑ l : L, ∑ p ∈ Finset.univ.filter (fun p : P => inc p l),
        (dist o (px p) ^ 2 + dist o (ly l) ^ 2 - dist (px p) (ly l) ^ 2) ≤
        ∑ l : L, 2 * dist o (ly l) * K_l l :=
      Finset.sum_le_sum fun l _ => sum_dist_sq_sub_le_dirClusterNorm o px _ (ly l)
    have hsplit : ∑ l : L, ∑ p ∈ Finset.univ.filter (fun p : P => inc p l),
        (dist o (px p) ^ 2 + dist o (ly l) ^ 2 - dist (px p) (ly l) ^ 2) =
        M * A + M * B - M * e := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hsum_P, hsum_L, hsum_e]
    have hfactor : ∑ l : L, 2 * dist o (ly l) * K_l l =
        2 * ∑ l : L, dist o (ly l) * K_l l := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    linarith
  -- Cauchy–Schwarz on `∑ l : L, dist o (ly l) * K_l l`
  have hCS : (∑ l : L, dist o (ly l) * K_l l) ^ 2 ≤
      (∑ l : L, dist o (ly l) ^ 2) * ∑ l : L, K_l l ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun l => dist o (ly l)) K_l
  have hB_sum : (dL : ℝ) * ∑ l : L, dist o (ly l) ^ 2 = M * B := by
    dsimp only [B]; rw [hM_L]; field_simp [ne_of_gt hL_pos]
  have hA_nn : 0 ≤ A := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (le_of_lt hP_pos)
  have hB_nn : 0 ≤ B := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (le_of_lt hL_pos)
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by linarith
  have hprod_bound : ((q : ℝ) + 1) * (dL : ℝ) * (∑ l : L, dist o (ly l) * K_l l) ^ 2 ≤
      (dL : ℝ) * M ^ 2 * A * B := by
    calc ((q : ℝ) + 1) * (dL : ℝ) * (∑ l : L, dist o (ly l) * K_l l) ^ 2
        ≤ ((q : ℝ) + 1) * (dL : ℝ) * ((∑ l : L, dist o (ly l) ^ 2) * ∑ l : L, K_l l ^ 2) :=
          mul_le_mul_of_nonneg_left hCS (mul_nonneg (le_of_lt hq1_pos) (le_of_lt hdL_real_pos))
      _ = ((dL : ℝ) * ∑ l : L, dist o (ly l) ^ 2) * (((q : ℝ) + 1) * ∑ l : L, K_l l ^ 2) := by
          ring
      _ ≤ (M * B) * ((dL : ℝ) * M * A) := by
          rw [hB_sum]
          exact mul_le_mul_of_nonneg_left hK (mul_nonneg (le_of_lt hM_real_pos) hB_nn)
      _ = (dL : ℝ) * M ^ 2 * A * B := by ring
  have hsq_q1 : ((q : ℝ) + 1) * (∑ l : L, dist o (ly l) * K_l l) ^ 2 ≤ M ^ 2 * A * B := by
    have h1 : (dL : ℝ) * (((q : ℝ) + 1) * (∑ l : L, dist o (ly l) * K_l l) ^ 2) ≤
        (dL : ℝ) * (M ^ 2 * A * B) := by linarith
    exact le_of_mul_le_mul_left h1 hdL_real_pos
  have hsq_q : (q : ℝ) * (2 * ∑ l : L, dist o (ly l) * K_l l) ^ 2 ≤ M ^ 2 * (A + B) ^ 2 := by
    have hstep1 : (q : ℝ) * (∑ l : L, dist o (ly l) * K_l l) ^ 2 ≤ M ^ 2 * A * B := by
      have hnn : 0 ≤ (∑ l : L, dist o (ly l) * K_l l) ^ 2 := sq_nonneg _
      nlinarith
    have hAB : 4 * A * B ≤ (A + B) ^ 2 := by nlinarith [sq_nonneg (A - B)]
    nlinarith [sq_nonneg M]
  -- Deduce `2 * ∑ r_l * K_l ≤ M * q^{-1/2} * (A + B)`
  have hqpow_sq : ((q : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (q : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast ((q : ℝ) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul (le_of_lt hq_pos)]
    norm_num
    exact Real.rpow_neg_one (q : ℝ)
  have hrhs_nn : 0 ≤ M * (q : ℝ) ^ (-(1 / 2 : ℝ)) * (A + B) :=
    mul_nonneg (mul_nonneg (le_of_lt hM_real_pos) (Real.rpow_nonneg (le_of_lt hq_pos) _))
      (add_nonneg hA_nn hB_nn)
  have hsq_final : (2 * ∑ l : L, dist o (ly l) * K_l l) ^ 2 ≤
      (M * (q : ℝ) ^ (-(1 / 2 : ℝ)) * (A + B)) ^ 2 := by
    have h1 : (q : ℝ) * (M * (q : ℝ) ^ (-(1 / 2 : ℝ)) * (A + B)) ^ 2 = M ^ 2 * (A + B) ^ 2 := by
      calc (q : ℝ) * (M * (q : ℝ) ^ (-(1 / 2 : ℝ)) * (A + B)) ^ 2
          = M ^ 2 * (A + B) ^ 2 * ((q : ℝ) * ((q : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2) := by ring
        _ = M ^ 2 * (A + B) ^ 2 * ((q : ℝ) * (q : ℝ)⁻¹) := by rw [hqpow_sq]
        _ = M ^ 2 * (A + B) ^ 2 := by rw [mul_inv_cancel₀ (ne_of_gt hq_pos), mul_one]
    exact le_of_mul_le_mul_left (by linarith) hq_pos
  have h2sum_le : 2 * ∑ l : L, dist o (ly l) * K_l l ≤
      M * (q : ℝ) ^ (-(1 / 2 : ℝ)) * (A + B) := by
    have hnn : 0 ≤ 2 * ∑ l : L, dist o (ly l) * K_l l :=
      mul_nonneg zero_le_two (Finset.sum_nonneg fun l _ =>
        mul_nonneg dist_nonneg (dirClusterNorm_nonneg o px _))
    nlinarith
  have hM_fin : M * (A + B - e) ≤ M * ((q : ℝ) ^ (-(1 / 2 : ℝ)) * (A + B)) := by linarith
  have hfin := le_of_mul_le_mul_left hM_fin hM_real_pos
  linarith

/-! ## Section 5: Part 4 — Case (I2) (`FQ × FQ` affine plane) -/

private lemma affine_secants_description {FQ K : Type} [Field FQ] [Fintype FQ] [Field K]
    (φ : FQ →+* K) :
    let emb : FQ × FQ → K × K := fun p => (φ p.1, φ p.2)
    let S : Finset (K × K) := Finset.univ.image emb
    let collinear : K × K → K × K → K × K → Prop :=
      fun a b c => (b.1 - a.1) * (c.2 - a.2) = (c.1 - a.1) * (b.2 - a.2)
    let secants : Finset (Finset (K × K)) :=
      ((S.product S).filter (fun p => p.1 ≠ p.2)).image
        (fun p => S.filter (fun c => collinear p.1 p.2 c))
    let lineFinset : (FQ × FQ) ⊕ FQ → Finset (K × K) := fun ℓ =>
      match ℓ with
      | Sum.inl (m, b) => (Finset.univ.filter fun p : FQ × FQ => p.2 = m * p.1 + b).image emb
      | Sum.inr b => (Finset.univ.filter fun p : FQ × FQ => p.1 = b).image emb
    Function.Injective emb ∧
    Function.Injective lineFinset ∧
    secants = Finset.univ.image lineFinset ∧
    (∀ p : FQ × FQ, (secants.filter (fun C => emb p ∈ C)).card = Fintype.card FQ + 1) := by
  intro emb S collinear secants lineFinset
  have hφ_inj : Function.Injective φ := φ.injective
  have hemb_inj : Function.Injective emb := by
    intro p₁ p₂ h
    have h1 : φ p₁.1 = φ p₂.1 := congrArg Prod.fst h
    have h2 : φ p₁.2 = φ p₂.2 := congrArg Prod.snd h
    exact Prod.ext (hφ_inj h1) (hφ_inj h2)
  have hcol_iff : ∀ p₁ p₂ r : FQ × FQ,
      collinear (emb p₁) (emb p₂) (emb r) ↔
        (p₂.1 - p₁.1) * (r.2 - p₁.2) = (r.1 - p₁.1) * (p₂.2 - p₁.2) := by
    intro p₁ p₂ r
    dsimp only [collinear, emb]
    rw [← map_sub, ← map_sub, ← map_mul, ← map_sub, ← map_sub, ← map_mul]
    exact hφ_inj.eq_iff
  have hmem_line : ∀ (ℓ : (FQ × FQ) ⊕ FQ) (p : FQ × FQ),
      emb p ∈ lineFinset ℓ ↔
        match ℓ with
        | Sum.inl (m, b) => p.2 = m * p.1 + b
        | Sum.inr b => p.1 = b := by
    intro ℓ p
    cases ℓ with
    | inl mb =>
      rcases mb with ⟨m, b⟩
      simp [lineFinset, hemb_inj.eq_iff]
    | inr b =>
      simp [lineFinset, hemb_inj.eq_iff]
  have hline_inj : Function.Injective lineFinset := by
    intro ℓ₁ ℓ₂ h
    have hmem : ∀ p : FQ × FQ, emb p ∈ lineFinset ℓ₁ ↔ emb p ∈ lineFinset ℓ₂ := fun p => by
      rw [h]
    cases ℓ₁ with
    | inl mb₁ =>
      rcases mb₁ with ⟨m₁, b₁⟩
      cases ℓ₂ with
      | inl mb₂ =>
        rcases mb₂ with ⟨m₂, b₂⟩
        have h0 := (hmem_line (Sum.inl (m₂, b₂)) (0, b₁)).mp
          ((hmem (0, b₁)).mp ((hmem_line (Sum.inl (m₁, b₁)) (0, b₁)).mpr (by simp)))
        have h1 := (hmem_line (Sum.inl (m₂, b₂)) (1, m₁ + b₁)).mp
          ((hmem (1, m₁ + b₁)).mp ((hmem_line (Sum.inl (m₁, b₁)) (1, m₁ + b₁)).mpr (by simp)))
        simp only [mul_zero, zero_add] at h0
        simp only [mul_one] at h1
        have hm : m₁ = m₂ := by linear_combination h1 - h0
        subst h0; subst hm; rfl
      | inr c =>
        have h0 := (hmem_line (Sum.inr c) (0, b₁)).mp
          ((hmem (0, b₁)).mp ((hmem_line (Sum.inl (m₁, b₁)) (0, b₁)).mpr (by simp)))
        have h1 := (hmem_line (Sum.inr c) (1, m₁ + b₁)).mp
          ((hmem (1, m₁ + b₁)).mp ((hmem_line (Sum.inl (m₁, b₁)) (1, m₁ + b₁)).mpr (by simp)))
        exact absurd (h0.trans h1.symm) zero_ne_one
    | inr c₁ =>
      cases ℓ₂ with
      | inl mb₂ =>
        rcases mb₂ with ⟨m₂, b₂⟩
        have h0 := (hmem_line (Sum.inr c₁) (0, b₂)).mp
          ((hmem (0, b₂)).mpr ((hmem_line (Sum.inl (m₂, b₂)) (0, b₂)).mpr (by simp)))
        have h1 := (hmem_line (Sum.inr c₁) (1, m₂ + b₂)).mp
          ((hmem (1, m₂ + b₂)).mpr ((hmem_line (Sum.inl (m₂, b₂)) (1, m₂ + b₂)).mpr (by simp)))
        exact absurd (h0.trans h1.symm) zero_ne_one
      | inr c₂ =>
        have h0 := (hmem_line (Sum.inr c₂) (c₁, 0)).mp
          ((hmem (c₁, 0)).mp ((hmem_line (Sum.inr c₁) (c₁, 0)).mpr rfl))
        dsimp only at h0
        rw [h0]
  have hsec_eq : secants = Finset.univ.image lineFinset := by
    ext C
    simp only [secants, Finset.product_eq_sprod, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hab⟩, rfl⟩
      rcases Finset.mem_image.mp ha with ⟨p₁, _, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨p₂, _, rfl⟩
      have hp12 : p₁ ≠ p₂ := fun h => hab (congrArg emb h)
      by_cases hx : p₁.1 = p₂.1
      · refine ⟨Sum.inr p₁.1, ?_⟩
        have hy : p₂.2 - p₁.2 ≠ 0 := sub_ne_zero.mpr fun h => hp12 (Prod.ext hx h.symm)
        ext c
        simp only [Finset.mem_filter, lineFinset, Finset.mem_image, Finset.mem_univ, true_and, S]
        constructor
        · rintro ⟨r, hr, rfl⟩
          refine ⟨⟨r, rfl⟩, (hcol_iff p₁ p₂ r).mpr ?_⟩
          rw [hr, hx]; ring
        · rintro ⟨⟨r, rfl⟩, hcol⟩
          refine ⟨r, ?_, rfl⟩
          have h := (hcol_iff p₁ p₂ r).mp hcol
          rw [← hx, sub_self, zero_mul] at h
          rcases mul_eq_zero.mp h.symm with h0 | h0
          · exact sub_eq_zero.mp h0
          · exact absurd h0 hy
      · let m : FQ := (p₂.2 - p₁.2) / (p₂.1 - p₁.1)
        let b0 : FQ := p₁.2 - m * p₁.1
        have hdx : p₂.1 - p₁.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
        refine ⟨Sum.inl (m, b0), ?_⟩
        ext c
        simp only [Finset.mem_filter, lineFinset, Finset.mem_image, Finset.mem_univ, true_and, S]
        constructor
        · rintro ⟨r, hr, rfl⟩
          refine ⟨⟨r, rfl⟩, (hcol_iff p₁ p₂ r).mpr ?_⟩
          have hm : (p₂.1 - p₁.1) * m = p₂.2 - p₁.2 := mul_div_cancel₀ _ hdx
          rw [hr]; dsimp only [b0]
          calc (p₂.1 - p₁.1) * (m * r.1 + (p₁.2 - m * p₁.1) - p₁.2)
              = (r.1 - p₁.1) * ((p₂.1 - p₁.1) * m) := by ring
            _ = (r.1 - p₁.1) * (p₂.2 - p₁.2) := by rw [hm]
        · rintro ⟨⟨r, rfl⟩, hcol⟩
          refine ⟨r, ?_, rfl⟩
          have h := (hcol_iff p₁ p₂ r).mp hcol
          have hm : (p₂.1 - p₁.1) * m = p₂.2 - p₁.2 := mul_div_cancel₀ _ hdx
          have h2 : (p₂.1 - p₁.1) * (r.2 - (m * r.1 + b0)) = 0 := by
            dsimp only [b0]
            calc (p₂.1 - p₁.1) * (r.2 - (m * r.1 + (p₁.2 - m * p₁.1)))
                = (p₂.1 - p₁.1) * (r.2 - p₁.2) - (r.1 - p₁.1) * ((p₂.1 - p₁.1) * m) := by ring
              _ = (p₂.1 - p₁.1) * (r.2 - p₁.2) - (r.1 - p₁.1) * (p₂.2 - p₁.2) := by rw [hm]
              _ = 0 := sub_eq_zero.mpr h
          exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hdx)
    · rintro ⟨ℓ, rfl⟩
      cases ℓ with
      | inl mb =>
        rcases mb with ⟨m, b⟩
        refine ⟨(emb (0, b), emb (1, m + b)), ⟨⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
          Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,
          fun h => zero_ne_one (congrArg Prod.fst (hemb_inj h))⟩, ?_⟩
        ext c
        simp only [Finset.mem_filter, lineFinset, Finset.mem_image, Finset.mem_univ, true_and, S]
        constructor
        · rintro ⟨⟨r, rfl⟩, hcol⟩
          refine ⟨r, ?_, rfl⟩
          have h := (hcol_iff (0, b) (1, m + b) r).mp hcol
          linear_combination h
        · rintro ⟨r, hr, rfl⟩
          refine ⟨⟨r, rfl⟩, (hcol_iff (0, b) (1, m + b) r).mpr ?_⟩
          rw [hr]; ring
      | inr b =>
        refine ⟨(emb (b, 0), emb (b, 1)), ⟨⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
          Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,
          fun h => zero_ne_one (congrArg Prod.snd (hemb_inj h))⟩, ?_⟩
        ext c
        simp only [Finset.mem_filter, lineFinset, Finset.mem_image, Finset.mem_univ, true_and, S]
        constructor
        · rintro ⟨⟨r, rfl⟩, hcol⟩
          refine ⟨r, ?_, rfl⟩
          have h := (hcol_iff (b, 0) (b, 1) r).mp hcol
          linear_combination -h
        · rintro ⟨r, hr, rfl⟩
          refine ⟨⟨r, rfl⟩, (hcol_iff (b, 0) (b, 1) r).mpr ?_⟩
          rw [hr]; ring
  -- Count secants through `emb p`
  have hdeg : ∀ p : FQ × FQ,
      (secants.filter (fun C => emb p ∈ C)).card = Fintype.card FQ + 1 := by
    intro p
    rw [hsec_eq, Finset.filter_image, Finset.card_image_of_injective _ hline_inj]
    let f : Option FQ → (FQ × FQ) ⊕ FQ := fun o =>
      match o with
      | some m => Sum.inl (m, p.2 - m * p.1)
      | none => Sum.inr p.1
    have hf_inj : Function.Injective f := by
      intro o₁ o₂ h
      cases o₁ <;> cases o₂ <;> simp [f] at h ⊢
      exact h.1
    have hfilt : Finset.univ.filter (fun ℓ => emb p ∈ lineFinset ℓ) = Finset.univ.image f := by
      ext ℓ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hmem_line]
      constructor
      · intro h
        cases ℓ with
        | inl mb =>
          rcases mb with ⟨m, b⟩
          refine ⟨some m, ?_⟩
          simp only [f, Sum.inl.injEq, Prod.mk.injEq, true_and]
          linear_combination h
        | inr b =>
          refine ⟨none, ?_⟩
          simp only [f, Sum.inr.injEq]
          exact h
      · rintro ⟨o, rfl⟩
        cases o with
        | some m => simp [f]
        | none => simp [f]
    rw [hfilt, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_option]
  exact ⟨hemb_inj, hline_inj, hsec_eq, hdeg⟩

private lemma part4_I2 (Fq : Type) [Field Fq] [Fintype Fq]
    (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
    (X : Type) [MetricSpace X] [SquaredMidpointSpace X]
    (hEucl :
      let collinear : K × K → K × K → K × K → Prop :=
        fun a b c => (b.1 - a.1) * (c.2 - a.2) = (c.1 - a.1) * (b.2 - a.2)
      let secants : Finset (K × K) → Finset (Finset (K × K)) :=
        fun S => ((S.product S).filter (fun p => p.1 ≠ p.2)).image
          (fun p => S.filter (fun c => collinear p.1 p.2 c))
      ∀ (S : Finset (K × K)), 2 ≤ S.card →
        ∀ (x : K × K → X) (o : X),
          (∀ z : X, ∑ i ∈ S, dist o (x i) ^ 2 ≤ ∑ i ∈ S, dist z (x i) ^ 2) →
          ∑ L ∈ secants S, dirClusterNorm o x L ^ 2 ≤
            ∑ i ∈ S, ((((secants S).filter (fun L => i ∈ L)).card - 1 : ℕ) : ℝ) *
              dist o (x i) ^ 2)
    (R : ℕ) (_hR : 1 ≤ R)
    (FQ : Type) [Field FQ] [Fintype FQ] [Algebra Fq FQ] (_hfin : Module.finrank Fq FQ = R)
    (px : FQ × FQ → X) (ly : (Fq × FQ) ⊕ FQ → X) :
    let inc : FQ × FQ → (Fq × FQ) ⊕ FQ → Prop := fun p l =>
      match l with
      | Sum.inl (a, b) => p.2 = algebraMap Fq FQ a * p.1 + b
      | Sum.inr b => p.1 = b
    IncidenceEnergyBound (Fintype.card Fq) X inc px ly := by
  intro inc o ho
  let φ : FQ →+* K := (IsAlgClosed.lift : FQ →ₐ[Fq] K).toRingHom
  let emb : FQ × FQ → K × K := fun p => (φ p.1, φ p.2)
  let S : Finset (K × K) := Finset.univ.image emb
  let collinear : K × K → K × K → K × K → Prop :=
    fun a b c => (b.1 - a.1) * (c.2 - a.2) = (c.1 - a.1) * (b.2 - a.2)
  let secants : Finset (Finset (K × K)) :=
    ((S.product S).filter (fun p => p.1 ≠ p.2)).image
      (fun p => S.filter (fun c => collinear p.1 p.2 c))
  let lineFinset : (FQ × FQ) ⊕ FQ → Finset (K × K) := fun ℓ =>
    match ℓ with
    | Sum.inl (m, b) => (Finset.univ.filter fun p : FQ × FQ => p.2 = m * p.1 + b).image emb
    | Sum.inr b => (Finset.univ.filter fun p : FQ × FQ => p.1 = b).image emb
  obtain ⟨hemb_inj, hline_inj, hsec_eq, hdeg_sec⟩ := affine_secants_description φ
  have hemb_inj : Function.Injective emb := hemb_inj
  have hline_inj : Function.Injective lineFinset := hline_inj
  let Q : ℕ := Fintype.card FQ
  let q : ℕ := Fintype.card Fq
  have hQ_ge2 : 2 ≤ Q := Fintype.one_lt_card
  have hq_ge2 : 2 ≤ q := Fintype.one_lt_card
  -- Biregularity of `(FQ × FQ, (Fq × FQ) ⊕ FQ, inc)`
  have hdP : ∀ p : FQ × FQ, (Finset.univ.filter fun l : (Fq × FQ) ⊕ FQ => inc p l).card = q + 1 := by
    intro p
    let f : Option Fq → (Fq × FQ) ⊕ FQ := fun o =>
      match o with
      | some a => Sum.inl (a, p.2 - algebraMap Fq FQ a * p.1)
      | none => Sum.inr p.1
    have hf_inj : Function.Injective f := by
      intro o₁ o₂ h
      cases o₁ <;> cases o₂ <;> simp [f] at h ⊢
      exact h.1
    have hfilt : Finset.univ.filter (fun l : (Fq × FQ) ⊕ FQ => inc p l) = Finset.univ.image f := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h
        cases l with
        | inl ab =>
          rcases ab with ⟨a, b⟩
          refine ⟨some a, ?_⟩
          simp only [f, Sum.inl.injEq, Prod.mk.injEq, true_and]
          dsimp only [inc] at h; linear_combination h
        | inr b =>
          refine ⟨none, ?_⟩
          simp only [f, Sum.inr.injEq]; exact h
      · rintro ⟨o', rfl⟩
        cases o' with
        | some a => simp [f, inc]
        | none => simp [f, inc]
    rw [hfilt, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_option]
  have hdL : ∀ l : (Fq × FQ) ⊕ FQ, (Finset.univ.filter fun p : FQ × FQ => inc p l).card = Q := by
    intro l
    cases l with
    | inl ab =>
      rcases ab with ⟨a, b⟩
      let g : FQ → FQ × FQ := fun x => (x, algebraMap Fq FQ a * x + b)
      have hg_inj : Function.Injective g := fun x₁ x₂ h => congrArg Prod.fst h
      have hfilt : Finset.univ.filter (fun p : FQ × FQ => inc p (Sum.inl (a, b))) =
          Finset.univ.image g := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, inc, g]
        exact ⟨fun h => ⟨p.1, Prod.ext rfl h.symm⟩, fun ⟨x, hx⟩ => by rw [← hx]⟩
      rw [hfilt, Finset.card_image_of_injective _ hg_inj, Finset.card_univ]
    | inr b =>
      let g : FQ → FQ × FQ := fun y => (b, y)
      have hg_inj : Function.Injective g := fun y₁ y₂ h => congrArg Prod.snd h
      have hfilt : Finset.univ.filter (fun p : FQ × FQ => inc p (Sum.inr b)) =
          Finset.univ.image g := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, inc, g]
        exact ⟨fun h => ⟨p.2, Prod.ext h.symm rfl⟩, fun ⟨y, hy⟩ => by rw [← hy]⟩
      rw [hfilt, Finset.card_image_of_injective _ hg_inj, Finset.card_univ]
  have hM_card : (Finset.univ.filter fun pl : (FQ × FQ) × ((Fq × FQ) ⊕ FQ) =>
      inc pl.1 pl.2).card = Fintype.card (FQ × FQ) * (q + 1) := by
    have h1 : (Finset.univ.filter fun pl : (FQ × FQ) × ((Fq × FQ) ⊕ FQ) => inc pl.1 pl.2).card =
        ∑ p : FQ × FQ, (Finset.univ.filter fun l : (Fq × FQ) ⊕ FQ => inc p l).card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [← Fintype.sum_prod_type']
    rw [h1]
    simp [hdP, Finset.sum_const, smul_eq_mul]
  have hM_pos : 0 < (Finset.univ.filter fun pl : (FQ × FQ) × ((Fq × FQ) ⊕ FQ) =>
      inc pl.1 pl.2).card := by
    rw [hM_card]
    have hP_pos : 0 < Fintype.card (FQ × FQ) := Fintype.card_pos
    exact Nat.mul_pos hP_pos (Nat.succ_pos q)
  -- Apply `hEucl` on `S = emb(FQ × FQ)`
  have hS_card : 2 ≤ S.card := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_prod]
    nlinarith
  let x : K × K → X := fun c => if h : ∃ p : FQ × FQ, emb p = c then px h.choose else o
  have hx_emb : ∀ p : FQ × FQ, x (emb p) = px p := fun p => by
    have hex : ∃ p' : FQ × FQ, emb p' = emb p := ⟨p, rfl⟩
    dsimp only [x]
    rw [dif_pos hex]
    exact congrArg px (hemb_inj hex.choose_spec)
  have ho_S : ∀ z : X, ∑ i ∈ S, dist o (x i) ^ 2 ≤ ∑ i ∈ S, dist z (x i) ^ 2 := by
    intro z
    dsimp only [S]
    rw [Finset.sum_image (fun a _ b _ hab => hemb_inj hab),
      Finset.sum_image (fun a _ b _ hab => hemb_inj hab)]
    simp_rw [hx_emb]
    exact ho z
  have hE := hEucl S hS_card x o ho_S
  -- Embed `L = (Fq × FQ) ⊕ FQ` injectively into `secants`
  let mapL : (Fq × FQ) ⊕ FQ → (FQ × FQ) ⊕ FQ := fun l =>
    match l with
    | Sum.inl (a, b) => Sum.inl (algebraMap Fq FQ a, b)
    | Sum.inr b => Sum.inr b
  have hmapL_inj : Function.Injective mapL := by
    intro l₁ l₂ h
    cases l₁ <;> cases l₂ <;> simp [mapL] at h
    · exact congrArg Sum.inl (Prod.ext h.1 h.2)
    · exact congrArg Sum.inr h
  let embedL : (Fq × FQ) ⊕ FQ → Finset (K × K) := fun l => lineFinset (mapL l)
  have hembedL_inj : Function.Injective embedL := hline_inj.comp hmapL_inj
  have hembedL_sub : Finset.univ.image embedL ⊆ secants := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨l, _, rfl⟩
    dsimp only [secants, S]
    rw [hsec_eq]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (mapL l))
  have hembedL_eq : ∀ l : (Fq × FQ) ⊕ FQ,
      embedL l = (Finset.univ.filter (fun p : FQ × FQ => inc p l)).image emb := by
    intro l; cases l <;> rfl
  have hK_sum : ∑ l : (Fq × FQ) ⊕ FQ,
      dirClusterNorm o px (Finset.univ.filter (fun p : FQ × FQ => inc p l)) ^ 2 ≤
      (Q : ℝ) * ∑ p : FQ × FQ, dist o (px p) ^ 2 := by
    calc ∑ l : (Fq × FQ) ⊕ FQ,
            dirClusterNorm o px (Finset.univ.filter (fun p : FQ × FQ => inc p l)) ^ 2
        = ∑ l : (Fq × FQ) ⊕ FQ, dirClusterNorm o x (embedL l) ^ 2 := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hembedL_eq l, dirClusterNorm_image_eq o emb hemb_inj px x hx_emb]
      _ = ∑ C ∈ Finset.univ.image embedL, dirClusterNorm o x C ^ 2 := by
          rw [Finset.sum_image (fun a _ b _ hab => hembedL_inj hab)]
      _ ≤ ∑ C ∈ secants, dirClusterNorm o x C ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hembedL_sub fun _ _ _ => sq_nonneg _
      _ ≤ ∑ i ∈ S, ((((secants.filter (fun L => i ∈ L)).card - 1 : ℕ) : ℝ) * dist o (x i) ^ 2) :=
          hE
      _ = ∑ p : FQ × FQ, (Q : ℝ) * dist o (px p) ^ 2 := by
          dsimp only [S, secants]
          rw [Finset.sum_image (fun a _ b _ hab => hemb_inj hab)]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [hdeg_sec p, Nat.add_sub_cancel, hx_emb p]
      _ = (Q : ℝ) * ∑ p : FQ × FQ, dist o (px p) ^ 2 := (Finset.mul_sum _ _ _).symm
  -- Apply common biregular Cauchy–Schwarz lemma
  refine incidenceEnergyBound_of_clusterNorm_sq_bound (by omega) inc (q + 1) Q (by omega)
    hdP hdL hM_pos px ly o ?_
  have hP_pos : (0 : ℝ) < (Fintype.card (FQ × FQ) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := FQ × FQ)
  have hM_real : ((Finset.univ.filter fun pl : (FQ × FQ) × ((Fq × FQ) ⊕ FQ) =>
      inc pl.1 pl.2).card : ℝ) = (Fintype.card (FQ × FQ) : ℝ) * ((q : ℝ) + 1) := by
    rw [hM_card]; push_cast; rfl
  rw [hM_real]
  have hmul : ((q : ℝ) + 1) * ((Q : ℝ) * ∑ p : FQ × FQ, dist o (px p) ^ 2) =
      (Q : ℝ) * ((Fintype.card (FQ × FQ) : ℝ) * ((q : ℝ) + 1)) *
        ((∑ p : FQ × FQ, dist o (px p) ^ 2) / (Fintype.card (FQ × FQ) : ℝ)) := by
    field_simp [ne_of_gt hP_pos]
  rw [← hmul]
  exact mul_le_mul_of_nonneg_left hK_sum (by positivity)

/-! ## Section 6: Part 4 — Case (I1) (`PG(ℓ - 1, q)`) -/

private lemma pg_span_eq {Fq : Type} [Field Fq] {ℓ : ℕ}
    (p : { W : Submodule Fq (Fin ℓ → Fq) // Module.finrank Fq W = 1 })
    {v : Fin ℓ → Fq} (hv_mem : v ∈ p.1) (hv_ne : v ≠ 0) :
    Fq ∙ v = p.1 := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [Submodule.span_singleton_le_iff_mem]; exact hv_mem
  · rw [finrank_span_singleton hv_ne, p.2]

private lemma pg_finrank_sup_eq_two {Fq : Type} [Field Fq] {ℓ : ℕ}
    (p₁ p₂ : { W : Submodule Fq (Fin ℓ → Fq) // Module.finrank Fq W = 1 }) (hne : p₁ ≠ p₂) :
    Module.finrank Fq ↥(p₁.1 ⊔ p₂.1) = 2 := by
  have hinf : p₁.1 ⊓ p₂.1 = ⊥ := by
    have hle : Module.finrank Fq ↥(p₁.1 ⊓ p₂.1) ≤ 1 :=
      calc Module.finrank Fq ↥(p₁.1 ⊓ p₂.1) ≤ Module.finrank Fq ↥p₁.1 :=
            Submodule.finrank_mono inf_le_left
        _ = 1 := p₁.2
    by_contra hbot
    have hpos : Module.finrank Fq ↥(p₁.1 ⊓ p₂.1) ≠ 0 :=
      mt Submodule.finrank_eq_zero.mp hbot
    have heq1 : Module.finrank Fq ↥(p₁.1 ⊓ p₂.1) = 1 := by omega
    have h1 : p₁.1 ⊓ p₂.1 = p₁.1 := Submodule.eq_of_le_of_finrank_eq inf_le_left (heq1.trans p₁.2.symm)
    have h2 : p₁.1 ⊓ p₂.1 = p₂.1 := Submodule.eq_of_le_of_finrank_eq inf_le_right (heq1.trans p₂.2.symm)
    exact hne (Subtype.ext (h1.symm.trans h2))
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq p₁.1 p₂.1
  rw [hinf, finrank_bot, p₁.2, p₂.2] at hadd
  omega

private lemma pg_line_card (Fq : Type) [Field Fq] [Fintype Fq] (ℓ : ℕ)
    [Fintype { W : Submodule Fq (Fin ℓ → Fq) // Module.finrank Fq W = 1 }]
    (l : { W : Submodule Fq (Fin ℓ → Fq) // Module.finrank Fq W = 2 }) :
    (Finset.univ.filter
      (fun p : { W : Submodule Fq (Fin ℓ → Fq) // Module.finrank Fq W = 1 } => p.1 ≤ l.1)).card =
      Fintype.card Fq + 1 := by
  let P := { W : Submodule Fq (Fin ℓ → Fq) // Module.finrank Fq W = 1 }
  let B := Module.finBasisOfFinrankEq Fq l.1 l.2
  let b₀ : Fin ℓ → Fq := (B 0).1
  let b₁ : Fin ℓ → Fq := (B 1).1
  have hlin : ∀ c₀ c₁ : Fq, c₀ • b₀ + c₁ • b₁ = 0 → c₀ = 0 ∧ c₁ = 0 := by
    intro c₀ c₁ h
    have hsub : c₀ • B 0 + c₁ • B 1 = 0 := Subtype.ext h
    have hcomb : ∑ i : Fin 2, ![c₀, c₁] i • B i = 0 := by
      rw [Fin.sum_univ_two]; exact hsub
    have hzero := Fintype.linearIndependent_iff.mp B.linearIndependent ![c₀, c₁] hcomb
    exact ⟨hzero 0, hzero 1⟩
  have hb₁_ne : b₁ ≠ 0 := fun h => by
    have := (hlin 0 1 (by simp [h])).2; exact one_ne_zero this
  have hba_ne : ∀ a : Fq, b₀ + a • b₁ ≠ 0 := fun a h => by
    have := (hlin 1 a (by simpa using h)).1; exact one_ne_zero this
  let f : Option Fq → P := fun o =>
    match o with
    | none => ⟨Fq ∙ b₁, finrank_span_singleton hb₁_ne⟩
    | some a => ⟨Fq ∙ (b₀ + a • b₁), finrank_span_singleton (hba_ne a)⟩
  have hf_inj : Function.Injective f := by
    intro o₁ o₂ h
    have hsub : (f o₁).1 = (f o₂).1 := congrArg Subtype.val h
    cases o₁ with
    | none =>
      cases o₂ with
      | none => rfl
      | some a =>
        dsimp only [f] at hsub
        have hmem : b₀ + a • b₁ ∈ Fq ∙ b₁ := by
          rw [hsub]; exact Submodule.subset_span (Set.mem_singleton _)
        rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
        have := (hlin 1 (a - c) (by
          calc (1 : Fq) • b₀ + (a - c) • b₁ = (b₀ + a • b₁) - c • b₁ := by module
            _ = 0 := sub_eq_zero.mpr hc.symm)).1
        exact absurd this one_ne_zero
    | some a₁ =>
      cases o₂ with
      | none =>
        dsimp only [f] at hsub
        have hmem : b₀ + a₁ • b₁ ∈ Fq ∙ b₁ := by
          rw [← hsub]; exact Submodule.subset_span (Set.mem_singleton _)
        rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
        have := (hlin 1 (a₁ - c) (by
          calc (1 : Fq) • b₀ + (a₁ - c) • b₁ = (b₀ + a₁ • b₁) - c • b₁ := by module
            _ = 0 := sub_eq_zero.mpr hc.symm)).1
        exact absurd this one_ne_zero
      | some a₂ =>
        dsimp only [f] at hsub
        have hmem : b₀ + a₁ • b₁ ∈ Fq ∙ (b₀ + a₂ • b₁) := by
          rw [← hsub]; exact Submodule.subset_span (Set.mem_singleton _)
        rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
        have h0 := hlin (1 - c) (a₁ - c * a₂) (by
          calc (1 - c) • b₀ + (a₁ - c * a₂) • b₁
              = (b₀ + a₁ • b₁) - c • (b₀ + a₂ • b₁) := by module
            _ = 0 := sub_eq_zero.mpr hc.symm)
        have hc1 : c = 1 := (sub_eq_zero.mp h0.1).symm
        subst hc1
        simp only [one_mul, sub_eq_zero] at h0
        exact congrArg some h0.2
  have hfilt : Finset.univ.filter (fun p : P => p.1 ≤ l.1) = Finset.univ.image f := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hle
      have hne_bot : p.1 ≠ ⊥ := by
        intro h; have := p.2; rw [h, finrank_bot] at this; omega
      obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      have hp_eq : Fq ∙ v = p.1 := pg_span_eq p hv_mem hv_ne
      let vl : l.1 := ⟨v, hle hv_mem⟩
      let c₀ : Fq := B.repr vl 0
      let c₁ : Fq := B.repr vl 1
      have hv_comb : v = c₀ • b₀ + c₁ • b₁ := by
        have hsum := B.sum_repr vl
        rw [Fin.sum_univ_two] at hsum
        exact (congrArg Subtype.val hsum).symm
      by_cases hc₀ : c₀ = 0
      · have hc₁ : c₁ ≠ 0 := by
          intro h; apply hv_ne; rw [hv_comb, hc₀, h]; simp
        refine ⟨none, Subtype.ext ?_⟩
        rw [← hp_eq, hv_comb, hc₀, zero_smul, zero_add]
        exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 c₁ hc₁) b₁).symm
      · refine ⟨some (c₀⁻¹ * c₁), Subtype.ext ?_⟩
        rw [← hp_eq]
        have hv_eq : v = c₀ • (b₀ + (c₀⁻¹ * c₁) • b₁) := by
          rw [hv_comb, smul_add, smul_smul, mul_inv_cancel_left₀ hc₀]
        rw [hv_eq]
        exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 c₀ hc₀) _).symm
    · rintro ⟨o, rfl⟩
      cases o with
      | none =>
        change Fq ∙ b₁ ≤ l.1
        rw [Submodule.span_singleton_le_iff_mem]
        exact (B 1).2
      | some a =>
        change Fq ∙ (b₀ + a • b₁) ≤ l.1
        rw [Submodule.span_singleton_le_iff_mem]
        exact l.1.add_mem (B 0).2 (l.1.smul_mem a (B 1).2)
  rw [hfilt, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_option]

private lemma pg_point_deg_const (Fq : Type) [Field Fq] [Fintype Fq] (ℓ : ℕ)
    [Fintype { W : Submodule Fq (Fin ℓ → Fq) // Module.finrank Fq W = 2 }]
    (p₁ p₂ : { W : Submodule Fq (Fin ℓ → Fq) // Module.finrank Fq W = 1 }) :
    (Finset.univ.filter
      (fun l : { W : Submodule Fq (Fin ℓ → Fq) // Module.finrank Fq W = 2 } => p₁.1 ≤ l.1)).card =
    (Finset.univ.filter
      (fun l : { W : Submodule Fq (Fin ℓ → Fq) // Module.finrank Fq W = 2 } => p₂.1 ≤ l.1)).card := by
  let L := { W : Submodule Fq (Fin ℓ → Fq) // Module.finrank Fq W = 2 }
  obtain ⟨W₁, hW₁⟩ := Submodule.exists_isCompl p₁.1
  obtain ⟨W₂, hW₂⟩ := Submodule.exists_isCompl p₂.1
  have hfinW : Module.finrank Fq W₁ = Module.finrank Fq W₂ := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hW₁
    have h2 := Submodule.finrank_add_eq_of_isCompl hW₂
    rw [p₁.2] at h1; rw [p₂.2] at h2; omega
  let eP : p₁.1 ≃ₗ[Fq] p₂.1 := LinearEquiv.ofFinrankEq p₁.1 p₂.1 (p₁.2.trans p₂.2.symm)
  let eW : W₁ ≃ₗ[Fq] W₂ := LinearEquiv.ofFinrankEq W₁ W₂ hfinW
  let e : (Fin ℓ → Fq) ≃ₗ[Fq] (Fin ℓ → Fq) :=
    (Submodule.prodEquivOfIsCompl p₁.1 W₁ hW₁).symm.trans
      ((eP.prodCongr eW).trans (Submodule.prodEquivOfIsCompl p₂.1 W₂ hW₂))
  have he_p : p₁.1.map e.toLinearMap = p₂.1 := by
    have happly : ∀ (p q : Submodule Fq (Fin ℓ → Fq)) (h : IsCompl p q) (z : p),
        (p.prodEquivOfIsCompl q h) (z, 0) = z.1 := fun p q h z => by
      change (p.prodEquivOfIsCompl q h : p × q →ₗ[Fq] _) (z, 0) = z.1
      rw [Submodule.coe_prodEquivOfIsCompl]
      simp
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hsymm := Submodule.prodEquivOfIsCompl_symm_apply_left p₁.1 W₁ hW₁ ⟨x, hx⟩
      show (Submodule.prodEquivOfIsCompl p₂.1 W₂ hW₂)
        ((eP.prodCongr eW) ((Submodule.prodEquivOfIsCompl p₁.1 W₁ hW₁).symm x)) ∈ p₂.1
      rw [hsymm]
      simp only [LinearEquiv.prodCongr_apply, map_zero]
      rw [happly p₂.1 W₂ hW₂ (eP ⟨x, hx⟩)]
      exact (eP ⟨x, hx⟩).2
    · intro hy
      let x : p₁.1 := eP.symm ⟨y, hy⟩
      refine ⟨x.1, x.2, ?_⟩
      have hsymm := Submodule.prodEquivOfIsCompl_symm_apply_left p₁.1 W₁ hW₁ x
      show (Submodule.prodEquivOfIsCompl p₂.1 W₂ hW₂)
        ((eP.prodCongr eW) ((Submodule.prodEquivOfIsCompl p₁.1 W₁ hW₁).symm x.1)) = y
      rw [hsymm]
      simp only [LinearEquiv.prodCongr_apply, map_zero]
      rw [happly p₂.1 W₂ hW₂ (eP x)]
      simp [x]
  let g : L → L := fun l => ⟨l.1.map e.toLinearMap, by rw [LinearEquiv.finrank_map_eq, l.2]⟩
  have hg_inj : Function.Injective g := by
    intro l₁ l₂ h
    have hmap : l₁.1.map e.toLinearMap = l₂.1.map e.toLinearMap := congrArg Subtype.val h
    apply Subtype.ext
    ext v
    constructor
    · intro hv
      have : e v ∈ l₂.1.map e.toLinearMap := by rw [← hmap]; exact ⟨v, hv, rfl⟩
      rcases this with ⟨w, hw, hew⟩
      rwa [← e.injective hew]
    · intro hv
      have : e v ∈ l₁.1.map e.toLinearMap := by rw [hmap]; exact ⟨v, hv, rfl⟩
      rcases this with ⟨w, hw, hew⟩
      rwa [← e.injective hew]
  have hmap_filt : (Finset.univ.filter fun l : L => p₁.1 ≤ l.1).image g =
      Finset.univ.filter fun l : L => p₂.1 ≤ l.1 := by
    ext l
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨l₁, hl₁, rfl⟩
      rw [← he_p]
      exact Submodule.map_mono hl₁
    · intro hl₂
      let l₁ : L := ⟨l.1.map e.symm.toLinearMap, by rw [LinearEquiv.finrank_map_eq, l.2]⟩
      refine ⟨l₁, ?_, ?_⟩
      · intro v hv
        have hev : e v ∈ p₂.1 := by rw [← he_p]; exact ⟨v, hv, rfl⟩
        exact ⟨e v, hl₂ hev, e.symm_apply_apply v⟩
      · apply Subtype.ext; ext v
        simp only [g, l₁, Submodule.mem_map, LinearEquiv.coe_coe]
        exact ⟨fun ⟨w, ⟨u, hu, hwu⟩, hvw⟩ => by rw [← hvw, ← hwu, e.apply_symm_apply]; exact hu,
          fun hv => ⟨e.symm v, ⟨v, hv, rfl⟩, e.apply_symm_apply v⟩⟩
  rw [← hmap_filt, Finset.card_image_of_injective _ hg_inj]

private lemma pg_exists_generic_matrix (Fq : Type) [Field Fq] [Fintype Fq]
    (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K] (ℓ : ℕ)
    [Fintype { W : Submodule Fq (Fin ℓ → Fq) // Module.finrank Fq W = 1 }]
    (v : { W : Submodule Fq (Fin ℓ → Fq) // Module.finrank Fq W = 1 } → (Fin ℓ → Fq))
    (hv_mem : ∀ p, v p ∈ p.1) (hv_ne : ∀ p, v p ≠ 0) :
    ∃ M : Matrix (Fin 3) (Fin ℓ) K,
      (∀ p, (M *ᵥ (fun j => algebraMap Fq K (v p j))) 2 ≠ 0) ∧
      (∀ p₁ p₂ p₃, p₁ ≠ p₂ → ¬ p₃.1 ≤ p₁.1 ⊔ p₂.1 →
        Matrix.det (Matrix.of
          ![M *ᵥ (fun j => algebraMap Fq K (v p₁ j)),
            M *ᵥ (fun j => algebraMap Fq K (v p₂ j)),
            M *ᵥ (fun j => algebraMap Fq K (v p₃ j))]) ≠ 0) := by
  let P := { W : Submodule Fq (Fin ℓ → Fq) // Module.finrank Fq W = 1 }
  let vK : P → (Fin ℓ → K) := fun p j => algebraMap Fq K (v p j)
  -- Linear polynomial `∑ j, vK p j * X (2, j)` for each `p : P`
  let polyP : P → MvPolynomial (Fin 3 × Fin ℓ) K := fun p =>
    ∑ j : Fin ℓ, MvPolynomial.C (vK p j) * MvPolynomial.X ((2 : Fin 3), j)
  have hpolyP_ne : ∀ p : P, polyP p ≠ 0 := by
    intro p hzero
    have hex : ∃ j : Fin ℓ, v p j ≠ 0 := by
      by_contra h; push Not at h; exact hv_ne p (funext h)
    obtain ⟨j₀, hj₀⟩ := hex
    let a : Fin 3 × Fin ℓ → K := fun rj => if rj = (2, j₀) then 1 else 0
    have hev : MvPolynomial.eval a (polyP p) = 0 := by rw [hzero, map_zero]
    have hcalc : MvPolynomial.eval a (polyP p) = vK p j₀ := by
      simp only [polyP, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, a]
      rw [Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    rw [hcalc] at hev
    exact hj₀ ((algebraMap Fq K).injective (by simpa [vK] using hev))
  -- 3×3 determinant polynomial for each non-collinear triple `(p₁, p₂, p₃)`
  let detPoly : P × P × P → MvPolynomial (Fin 3 × Fin ℓ) K := fun t =>
    Matrix.det (Matrix.of fun r c : Fin 3 =>
      ∑ j : Fin ℓ, MvPolynomial.C (vK (![t.1, t.2.1, t.2.2] r) j) * MvPolynomial.X (c, j))
  let badTriples : Finset (P × P × P) :=
    Finset.univ.filter fun t => t.1 ≠ t.2.1 ∧ ¬ t.2.2.1 ≤ t.1.1 ⊔ t.2.1.1
  have hdetPoly_ne : ∀ t ∈ badTriples, detPoly t ≠ 0 := by
    intro ⟨p₁, p₂, p₃⟩ ht hzero
    simp only [badTriples, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rcases ht with ⟨hp12, hp3⟩
    -- Build `f : (Fin 3 → Fq) →ₗ[Fq] (Fin ℓ → Fq)` mapping `c ↦ ∑ r, c r • v_r` with `ker f = ⊥`
    let f : (Fin 3 → Fq) →ₗ[Fq] (Fin ℓ → Fq) :=
      { toFun := fun c => c 0 • v p₁ + c 1 • v p₂ + c 2 • v p₃
        map_add' := fun a b => by simp only [Pi.add_apply]; module
        map_smul' := fun r a => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; module }
    have hf_ker : LinearMap.ker f = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro c hc
      have hcomb : c 0 • v p₁ + c 1 • v p₂ + c 2 • v p₃ = 0 := hc
      have hc2 : c 2 = 0 := by
        by_contra h2
        have hv3 : v p₃ = (-(c 2)⁻¹ * c 0) • v p₁ + (-(c 2)⁻¹ * c 1) • v p₂ := by
          have h1 : c 2 • v p₃ = -(c 0 • v p₁ + c 1 • v p₂) := eq_neg_of_add_eq_zero_right hcomb
          calc v p₃ = (c 2)⁻¹ • (c 2 • v p₃) := by rw [inv_smul_smul₀ h2]
            _ = (c 2)⁻¹ • (-(c 0 • v p₁ + c 1 • v p₂)) := by rw [h1]
            _ = (-(c 2)⁻¹ * c 0) • v p₁ + (-(c 2)⁻¹ * c 1) • v p₂ := by module
        have hmem3 : v p₃ ∈ p₁.1 ⊔ p₂.1 := by
          rw [hv3]
          exact Submodule.add_mem _ (Submodule.mem_sup_left (p₁.1.smul_mem _ (hv_mem p₁)))
            (Submodule.mem_sup_right (p₂.1.smul_mem _ (hv_mem p₂)))
        apply hp3
        rw [← pg_span_eq p₃ (hv_mem p₃) (hv_ne p₃), Submodule.span_singleton_le_iff_mem]
        exact hmem3
      have hc1 : c 1 = 0 := by
        by_contra h1
        rw [hc2, zero_smul, add_zero] at hcomb
        have hv2 : v p₂ = (-(c 1)⁻¹ * c 0) • v p₁ := by
          have h' : c 1 • v p₂ = -(c 0 • v p₁) := eq_neg_of_add_eq_zero_right hcomb
          calc v p₂ = (c 1)⁻¹ • (c 1 • v p₂) := by rw [inv_smul_smul₀ h1]
            _ = (c 1)⁻¹ • (-(c 0 • v p₁)) := by rw [h']
            _ = (-(c 1)⁻¹ * c 0) • v p₁ := by module
        have hmem2 : v p₂ ∈ p₁.1 := by rw [hv2]; exact p₁.1.smul_mem _ (hv_mem p₁)
        have hle : p₂.1 ≤ p₁.1 := by
          rw [← pg_span_eq p₂ (hv_mem p₂) (hv_ne p₂), Submodule.span_singleton_le_iff_mem]
          exact hmem2
        exact hp12 (Subtype.ext (Submodule.eq_of_le_of_finrank_eq hle (p₂.2.trans p₁.2.symm)).symm)
      have hc0 : c 0 = 0 := by
        rw [hc2, hc1, zero_smul, zero_smul, add_zero, add_zero] at hcomb
        exact (smul_eq_zero.mp hcomb).resolve_right (hv_ne p₁)
      ext r; fin_cases r <;> simp [hc0, hc1, hc2]
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f hf_ker
    have hg_apply : ∀ (r c : Fin 3),
        ∑ j : Fin ℓ, v (![p₁, p₂, p₃] r) j * g (Pi.single j 1) c = if r = c then 1 else 0 := by
      intro r c
      have hvec : ∑ j : Fin ℓ, v (![p₁, p₂, p₃] r) j • (Pi.single j (1 : Fq) : Fin ℓ → Fq) =
          v (![p₁, p₂, p₃] r) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      have hgv : g (v (![p₁, p₂, p₃] r)) = Pi.single r 1 := by
        have hfr : f (Pi.single r 1) = v (![p₁, p₂, p₃] r) := by
          fin_cases r <;> simp [f]
        rw [← hfr]
        exact LinearMap.congr_fun hg (Pi.single r 1)
      have hsum : (g (∑ j : Fin ℓ, v (![p₁, p₂, p₃] r) j • (Pi.single j (1 : Fq) : Fin ℓ → Fq))) c =
          (Pi.single r (1 : Fq) : Fin 3 → Fq) c := by
        rw [hvec, hgv]
      rw [map_sum] at hsum
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hsum
      convert hsum using 2
      exact eq_comm
    -- Evaluate `detPoly (p₁, p₂, p₃)` at `M₀ (c, j) = algebraMap Fq K (g (Pi.single j 1) c)`
    let a : Fin 3 × Fin ℓ → K := fun cj => algebraMap Fq K (g (Pi.single cj.2 1) cj.1)
    have hev : MvPolynomial.eval a (detPoly (p₁, p₂, p₃)) = 0 := by rw [hzero, map_zero]
    have hmat : (MvPolynomial.eval a).mapMatrix
        (Matrix.of fun r c : Fin 3 =>
          ∑ j : Fin ℓ, MvPolynomial.C (vK (![p₁, p₂, p₃] r) j) * MvPolynomial.X (c, j)) =
        (1 : Matrix (Fin 3) (Fin 3) K) := by
      ext r c
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
        map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, a, vK, Matrix.one_apply]
      have hmap := congrArg (algebraMap Fq K) (hg_apply r c)
      rw [map_sum] at hmap
      simp only [map_mul, apply_ite (algebraMap Fq K), map_one, map_zero] at hmap
      exact hmap
    rw [RingHom.map_det, hmat, Matrix.det_one] at hev
    exact one_ne_zero hev
  -- Multiply all nonzero polynomials into a single nonzero polynomial `F`
  let F : MvPolynomial (Fin 3 × Fin ℓ) K :=
    (∏ p : P, polyP p) * (∏ t ∈ badTriples, detPoly t)
  have hF_ne : F ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · exact Finset.prod_ne_zero_iff.mpr fun p _ => hpolyP_ne p
    · exact Finset.prod_ne_zero_iff.mpr fun t ht => hdetPoly_ne t ht
  have hex : ∃ a : Fin 3 × Fin ℓ → K, MvPolynomial.eval a F ≠ 0 := by
    by_contra h
    push Not at h
    exact hF_ne (MvPolynomial.funext fun a => by rw [h a, map_zero])
  obtain ⟨a, ha⟩ := hex
  rw [map_mul, map_prod, map_prod] at ha
  have hprod1 : ∀ p : P, MvPolynomial.eval a (polyP p) ≠ 0 := fun p =>
    (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul ha)) p (Finset.mem_univ p)
  have hprod2 : ∀ t ∈ badTriples, MvPolynomial.eval a (detPoly t) ≠ 0 := fun t ht =>
    (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) t ht
  refine ⟨Matrix.of fun r j => a (r, j), ?_, ?_⟩
  · intro p
    have hp := hprod1 p
    simp only [polyP, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at hp
    convert hp using 1
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  · intro p₁ p₂ p₃ hp12 hp3
    have ht : (p₁, p₂, p₃) ∈ badTriples := by
      simp [badTriples, hp12, hp3]
    have hd := hprod2 (p₁, p₂, p₃) ht
    rw [RingHom.map_det] at hd
    convert hd using 2
    ext r c
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    fin_cases r <;> simp [Matrix.mulVec, dotProduct, vK, mul_comm]

private lemma pg_secants_description (Fq : Type) [Field Fq] [Fintype Fq]
    (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K] (ℓ : ℕ) (hℓ : 3 ≤ ℓ)
    [Fintype { W : Submodule Fq (Fin ℓ → Fq) // Module.finrank Fq W = 1 }]
    [Fintype { W : Submodule Fq (Fin ℓ → Fq) // Module.finrank Fq W = 2 }] :
    let P := { W : Submodule Fq (Fin ℓ → Fq) // Module.finrank Fq W = 1 }
    let L := { W : Submodule Fq (Fin ℓ → Fq) // Module.finrank Fq W = 2 }
    let collinear : K × K → K × K → K × K → Prop :=
      fun a b c => (b.1 - a.1) * (c.2 - a.2) = (c.1 - a.1) * (b.2 - a.2)
    ∃ emb : P → K × K,
      let S : Finset (K × K) := Finset.univ.image emb
      let secants : Finset (Finset (K × K)) :=
        ((S.product S).filter (fun p => p.1 ≠ p.2)).image
          (fun p => S.filter (fun c => collinear p.1 p.2 c))
      let lineFinset : L → Finset (K × K) :=
        fun l => (Finset.univ.filter fun p : P => p.1 ≤ l.1).image emb
      Function.Injective emb ∧
      Function.Injective lineFinset ∧
      secants = Finset.univ.image lineFinset ∧
      ∀ p : P, (secants.filter (fun C => emb p ∈ C)).card =
        (Finset.univ.filter fun l : L => p.1 ≤ l.1).card := by
  intro P L collinear
  -- Choose nonzero representative `v p ∈ p.1` for each `p : P`
  have hv_ex : ∀ p : P, ∃ w : Fin ℓ → Fq, w ∈ p.1 ∧ w ≠ 0 := fun p =>
    Submodule.exists_mem_ne_zero_of_ne_bot fun h => by
      have := p.2; rw [h, finrank_bot] at this; omega
  let v : P → (Fin ℓ → Fq) := fun p => (hv_ex p).choose
  have hv_mem : ∀ p : P, v p ∈ p.1 := fun p => (hv_ex p).choose_spec.1
  have hv_ne : ∀ p : P, v p ≠ 0 := fun p => (hv_ex p).choose_spec.2
  obtain ⟨M, hM_z, hM_det⟩ := pg_exists_generic_matrix Fq K ℓ v hv_mem hv_ne
  let w : P → (Fin 3 → K) := fun p => M *ᵥ (fun j => algebraMap Fq K (v p j))
  let emb : P → K × K := fun p => (w p 0 / w p 2, w p 1 / w p 2)
  let S : Finset (K × K) := Finset.univ.image emb
  let secants : Finset (Finset (K × K)) :=
    ((S.product S).filter (fun p => p.1 ≠ p.2)).image
      (fun p => S.filter (fun c => collinear p.1 p.2 c))
  let lineFinset : L → Finset (K × K) :=
    fun l => (Finset.univ.filter fun p : P => p.1 ≤ l.1).image emb
  -- Determinant formula relating `det ![w p₁, w p₂, w p₃]` and `collinear (emb p₁) (emb p₂) (emb p₃)`
  have hdet_eq : ∀ p₁ p₂ p₃ : P,
      Matrix.det (Matrix.of ![w p₁, w p₂, w p₃]) =
        w p₁ 2 * w p₂ 2 * w p₃ 2 *
          (((emb p₂).1 - (emb p₁).1) * ((emb p₃).2 - (emb p₁).2) -
           ((emb p₃).1 - (emb p₁).1) * ((emb p₂).2 - (emb p₁).2)) := by
    intro p₁ p₂ p₃
    have hz1 : w p₁ 2 ≠ 0 := hM_z p₁
    have hz2 : w p₂ 2 ≠ 0 := hM_z p₂
    have hz3 : w p₃ 2 ≠ 0 := hM_z p₃
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, emb]
    field_simp [hz1, hz2, hz3]
    ring
  have hcol_iff_det : ∀ p₁ p₂ p₃ : P,
      collinear (emb p₁) (emb p₂) (emb p₃) ↔ Matrix.det (Matrix.of ![w p₁, w p₂, w p₃]) = 0 := by
    intro p₁ p₂ p₃
    rw [hdet_eq p₁ p₂ p₃]
    have hz : w p₁ 2 * w p₂ 2 * w p₃ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hM_z p₁) (hM_z p₂)) (hM_z p₃)
    simp only [mul_eq_zero, hz, false_or, sub_eq_zero, collinear]
  -- Injectivity of `emb`
  have hemb_inj : Function.Injective emb := by
    intro p₁ p₂ heq
    by_contra hp12
    -- Pick `p₃` outside the 2-space `p₁.1 ⊔ p₂.1` (since `3 ≤ ℓ`)
    have hlt : p₁.1 ⊔ p₂.1 ≠ ⊤ := by
      intro htop
      have h1 := pg_finrank_sup_eq_two p₁ p₂ hp12
      rw [htop, finrank_top, Module.finrank_fin_fun] at h1
      omega
    have hex3 : ∃ u : Fin ℓ → Fq, u ∉ p₁.1 ⊔ p₂.1 := by
      by_contra h; push Not at h
      exact hlt (eq_top_iff.mpr fun u _ => h u)
    obtain ⟨u, hu⟩ := hex3
    have hu_ne : u ≠ 0 := fun h => hu (h ▸ (p₁.1 ⊔ p₂.1).zero_mem)
    let p₃ : P := ⟨Fq ∙ u, finrank_span_singleton hu_ne⟩
    have hp3 : ¬ p₃.1 ≤ p₁.1 ⊔ p₂.1 := by
      intro hle
      exact hu (hle (Submodule.subset_span (Set.mem_singleton u)))
    have hdet_ne : Matrix.det (Matrix.of ![w p₁, w p₂, w p₃]) ≠ 0 := hM_det p₁ p₂ p₃ hp12 hp3
    have hcol : collinear (emb p₁) (emb p₂) (emb p₃) := by
      rw [heq]; dsimp only [collinear]; ring
    exact hdet_ne ((hcol_iff_det p₁ p₂ p₃).mp hcol)
  -- Collinearity equivalence for `p₁ ≠ p₂`
  have hcol_iff_sup : ∀ (p₁ p₂ p₃ : P), p₁ ≠ p₂ →
      (collinear (emb p₁) (emb p₂) (emb p₃) ↔ p₃.1 ≤ p₁.1 ⊔ p₂.1) := by
    intro p₁ p₂ p₃ hp12
    rw [hcol_iff_det p₁ p₂ p₃]
    constructor
    · intro hdet
      by_contra hp3
      exact hM_det p₁ p₂ p₃ hp12 hp3 hdet
    · intro hp3
      have hv3 : v p₃ ∈ p₁.1 ⊔ p₂.1 := hp3 (hv_mem p₃)
      rcases Submodule.mem_sup.mp hv3 with ⟨u₁, hu₁, u₂, hu₂, hsum⟩
      rw [← pg_span_eq p₁ (hv_mem p₁) (hv_ne p₁)] at hu₁
      rw [← pg_span_eq p₂ (hv_mem p₂) (hv_ne p₂)] at hu₂
      rcases Submodule.mem_span_singleton.mp hu₁ with ⟨a₁, rfl⟩
      rcases Submodule.mem_span_singleton.mp hu₂ with ⟨a₂, rfl⟩
      have hw3 : ∀ r : Fin 3,
          w p₃ r = algebraMap Fq K a₁ * w p₁ r + algebraMap Fq K a₂ * w p₂ r := by
        intro r
        dsimp only [w]
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj : v p₃ j = a₁ * v p₁ j + a₂ * v p₂ j := by
          have := congrFun hsum.symm j
          simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this
        rw [hj, map_add, map_mul, map_mul]
        ring
      rw [Matrix.det_fin_three]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, hw3]
      ring
  -- `lineFinset` is injective and its image equals `secants`
  have hline_two_pts : ∀ l : L, ∃ p₁ p₂ : P, p₁ ≠ p₂ ∧ p₁.1 ≤ l.1 ∧ p₂.1 ≤ l.1 := by
    intro l
    have hcard := pg_line_card Fq ℓ l
    have hgt : 1 < (Finset.univ.filter fun p : P => p.1 ≤ l.1).card := by
      rw [hcard]; have : 1 < Fintype.card Fq := Fintype.one_lt_card; omega
    obtain ⟨p₁, hp₁, p₂, hp₂, hp12⟩ := Finset.one_lt_card.mp hgt
    exact ⟨p₁, p₂, hp12, (Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hp₂).2⟩
  have hline_inj : Function.Injective lineFinset := by
    intro l₁ l₂ h
    obtain ⟨p₁, p₂, hp12, h1, h2⟩ := hline_two_pts l₁
    have hmem : ∀ p : P, p.1 ≤ l₁.1 ↔ p.1 ≤ l₂.1 := fun p => by
      have hm : emb p ∈ lineFinset l₁ ↔ emb p ∈ lineFinset l₂ := by rw [h]
      simpa [lineFinset, hemb_inj.eq_iff] using hm
    have hsup_eq : p₁.1 ⊔ p₂.1 = l₁.1 :=
      Submodule.eq_of_le_of_finrank_eq (sup_le h1 h2)
        ((pg_finrank_sup_eq_two p₁ p₂ hp12).trans l₁.2.symm)
    have hle : l₁.1 ≤ l₂.1 := by
      rw [← hsup_eq]; exact sup_le ((hmem p₁).mp h1) ((hmem p₂).mp h2)
    exact Subtype.ext (Submodule.eq_of_le_of_finrank_eq hle (l₁.2.trans l₂.2.symm))
  have hsec_eq : secants = Finset.univ.image lineFinset := by
    ext C
    simp only [secants, Finset.product_eq_sprod, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hab⟩, rfl⟩
      rcases Finset.mem_image.mp ha with ⟨p₁, _, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨p₂, _, rfl⟩
      have hp12 : p₁ ≠ p₂ := fun h => hab (congrArg emb h)
      refine ⟨⟨p₁.1 ⊔ p₂.1, pg_finrank_sup_eq_two p₁ p₂ hp12⟩, ?_⟩
      ext c
      simp only [Finset.mem_filter, lineFinset, Finset.mem_image, Finset.mem_univ, true_and, S]
      constructor
      · rintro ⟨p₃, hp₃, rfl⟩
        exact ⟨⟨p₃, rfl⟩, (hcol_iff_sup p₁ p₂ p₃ hp12).mpr hp₃⟩
      · rintro ⟨⟨p₃, rfl⟩, hcol⟩
        exact ⟨p₃, (hcol_iff_sup p₁ p₂ p₃ hp12).mp hcol, rfl⟩
    · rintro ⟨l, rfl⟩
      obtain ⟨p₁, p₂, hp12, h1, h2⟩ := hline_two_pts l
      have hsup_eq : p₁.1 ⊔ p₂.1 = l.1 :=
        Submodule.eq_of_le_of_finrank_eq (sup_le h1 h2)
          ((pg_finrank_sup_eq_two p₁ p₂ hp12).trans l.2.symm)
      refine ⟨(emb p₁, emb p₂), ⟨⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
        Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, fun h => hp12 (hemb_inj h)⟩, ?_⟩
      ext c
      simp only [Finset.mem_filter, lineFinset, Finset.mem_image, Finset.mem_univ, true_and, S]
      constructor
      · rintro ⟨⟨p₃, rfl⟩, hcol⟩
        refine ⟨p₃, ?_, rfl⟩
        rw [← hsup_eq]; exact (hcol_iff_sup p₁ p₂ p₃ hp12).mp hcol
      · rintro ⟨p₃, hp₃, rfl⟩
        refine ⟨⟨p₃, rfl⟩, (hcol_iff_sup p₁ p₂ p₃ hp12).mpr ?_⟩
        rwa [hsup_eq]
  have hdeg_eq : ∀ p : P, (secants.filter (fun C => emb p ∈ C)).card =
      (Finset.univ.filter fun l : L => p.1 ≤ l.1).card := by
    intro p
    rw [hsec_eq, Finset.filter_image, Finset.card_image_of_injective _ hline_inj]
    congr 1; ext l
    simp [lineFinset, hemb_inj.eq_iff]
  exact ⟨emb, hemb_inj, hline_inj, hsec_eq, hdeg_eq⟩

private lemma part4_I1 (Fq : Type) [Field Fq] [Fintype Fq]
    (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
    (X : Type) [MetricSpace X] [SquaredMidpointSpace X]
    (hEucl :
      let collinear : K × K → K × K → K × K → Prop :=
        fun a b c => (b.1 - a.1) * (c.2 - a.2) = (c.1 - a.1) * (b.2 - a.2)
      let secants : Finset (K × K) → Finset (Finset (K × K)) :=
        fun S => ((S.product S).filter (fun p => p.1 ≠ p.2)).image
          (fun p => S.filter (fun c => collinear p.1 p.2 c))
      ∀ (S : Finset (K × K)), 2 ≤ S.card →
        ∀ (x : K × K → X) (o : X),
          (∀ z : X, ∑ i ∈ S, dist o (x i) ^ 2 ≤ ∑ i ∈ S, dist z (x i) ^ 2) →
          ∑ L ∈ secants S, dirClusterNorm o x L ^ 2 ≤
            ∑ i ∈ S, ((((secants S).filter (fun L => i ∈ L)).card - 1 : ℕ) : ℝ) *
              dist o (x i) ^ 2)
    (ℓ : ℕ) (hℓ : 3 ≤ ℓ)
    [Fintype { W : Submodule Fq (Fin ℓ → Fq) // Module.finrank Fq W = 1 }]
    [Fintype { W : Submodule Fq (Fin ℓ → Fq) // Module.finrank Fq W = 2 }]
    (px : { W : Submodule Fq (Fin ℓ → Fq) // Module.finrank Fq W = 1 } → X)
    (ly : { W : Submodule Fq (Fin ℓ → Fq) // Module.finrank Fq W = 2 } → X) :
    IncidenceEnergyBound (Fintype.card Fq) X (fun p l => p.1 ≤ l.1) px ly := by
  let P := { W : Submodule Fq (Fin ℓ → Fq) // Module.finrank Fq W = 1 }
  let L := { W : Submodule Fq (Fin ℓ → Fq) // Module.finrank Fq W = 2 }
  intro o ho
  obtain ⟨emb, hemb_inj, hline_inj, hsec_eq, hdeg_eq⟩ := pg_secants_description Fq K ℓ hℓ
  let S : Finset (K × K) := Finset.univ.image emb
  let collinear : K × K → K × K → K × K → Prop :=
    fun a b c => (b.1 - a.1) * (c.2 - a.2) = (c.1 - a.1) * (b.2 - a.2)
  let secants : Finset (Finset (K × K)) :=
    ((S.product S).filter (fun p => p.1 ≠ p.2)).image
      (fun p => S.filter (fun c => collinear p.1 p.2 c))
  let lineFinset : L → Finset (K × K) :=
    fun l => (Finset.univ.filter fun p : P => p.1 ≤ l.1).image emb
  let q : ℕ := Fintype.card Fq
  have hq_ge2 : 2 ≤ q := Fintype.one_lt_card
  -- Construct a concrete 2-space `l₀ : L` so `L` is nonempty and `|P| ≥ q + 1 ≥ 2`
  have hL_ne : Nonempty L := by
    let e₀ : Fin ℓ → Fq := Pi.single ⟨0, by omega⟩ 1
    let e₁ : Fin ℓ → Fq := Pi.single ⟨1, by omega⟩ 1
    have he₀ : e₀ ≠ 0 := fun h => by
      have h0 := congrFun h ⟨0, by omega⟩
      simp [e₀] at h0
    have he₁ : e₁ ≠ 0 := fun h => by
      have h1 := congrFun h ⟨1, by omega⟩
      simp [e₁] at h1
    let p_e0 : P := ⟨Fq ∙ e₀, finrank_span_singleton he₀⟩
    let p_e1 : P := ⟨Fq ∙ e₁, finrank_span_singleton he₁⟩
    have hne : p_e0 ≠ p_e1 := by
      intro h
      have hsub : Fq ∙ e₀ = Fq ∙ e₁ := congrArg Subtype.val h
      have hmem : e₀ ∈ Fq ∙ e₁ := by
        rw [← hsub]; exact Submodule.subset_span (Set.mem_singleton _)
      rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
      have h0 : (c • e₁) ⟨0, by omega⟩ = e₀ ⟨0, by omega⟩ := congrFun hc ⟨0, by omega⟩
      simp [e₀, e₁] at h0
    exact ⟨⟨p_e0.1 ⊔ p_e1.1, pg_finrank_sup_eq_two p_e0 p_e1 hne⟩⟩
  have hP_ne : Nonempty P := pg_point_nonempty Fq ℓ hℓ
  let p₀ : P := Classical.arbitrary P
  let dP : ℕ := (Finset.univ.filter fun l : L => p₀.1 ≤ l.1).card
  have hdP : ∀ p : P, (Finset.univ.filter fun l : L => p.1 ≤ l.1).card = dP :=
    fun p => pg_point_deg_const Fq ℓ p p₀
  have hdL : ∀ l : L, (Finset.univ.filter fun p : P => p.1 ≤ l.1).card = q + 1 :=
    fun l => pg_line_card Fq ℓ l
  have hM_card_L : (Finset.univ.filter fun pl : P × L => pl.1.1 ≤ pl.2.1).card =
      Fintype.card L * (q + 1) := by
    have h1 : (Finset.univ.filter fun pl : P × L => pl.1.1 ≤ pl.2.1).card =
        ∑ l : L, (Finset.univ.filter fun p : P => p.1 ≤ l.1).card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [← Fintype.sum_prod_type_right']
    rw [h1]; simp [hdL, Finset.sum_const, smul_eq_mul]
  have hM_card_P : (Finset.univ.filter fun pl : P × L => pl.1.1 ≤ pl.2.1).card =
      Fintype.card P * dP := by
    have h1 : (Finset.univ.filter fun pl : P × L => pl.1.1 ≤ pl.2.1).card =
        ∑ p : P, (Finset.univ.filter fun l : L => p.1 ≤ l.1).card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [← Fintype.sum_prod_type']
    rw [h1]; simp [hdP, Finset.sum_const, smul_eq_mul]
  have hM_pos : 0 < (Finset.univ.filter fun pl : P × L => pl.1.1 ≤ pl.2.1).card := by
    rw [hM_card_L]
    exact Nat.mul_pos Fintype.card_pos (Nat.succ_pos q)
  have hS_card : 2 ≤ S.card := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ]
    obtain ⟨l₀⟩ := hL_ne
    have hle : (Finset.univ.filter fun p : P => p.1 ≤ l₀.1).card ≤ Fintype.card P :=
      Finset.card_filter_le _ _
    rw [hdL l₀] at hle
    exact le_trans (by dsimp only [q]; omega) hle
  -- Apply `hEucl` on `S = emb(P)`
  let x : K × K → X := fun c => if h : ∃ p : P, emb p = c then px h.choose else o
  have hx_emb : ∀ p : P, x (emb p) = px p := fun p => by
    have hex : ∃ p' : P, emb p' = emb p := ⟨p, rfl⟩
    dsimp only [x]
    rw [dif_pos hex]
    exact congrArg px (hemb_inj hex.choose_spec)
  have ho_S : ∀ z : X, ∑ i ∈ S, dist o (x i) ^ 2 ≤ ∑ i ∈ S, dist z (x i) ^ 2 := by
    intro z
    dsimp only [S]
    rw [Finset.sum_image (fun a _ b _ hab => hemb_inj hab),
      Finset.sum_image (fun a _ b _ hab => hemb_inj hab)]
    simp_rw [hx_emb]
    exact ho z
  have hE := hEucl S hS_card x o ho_S
  have hK_sum : ∑ l : L,
      dirClusterNorm o px (Finset.univ.filter fun p : P => p.1 ≤ l.1) ^ 2 ≤
      (dP : ℝ) * ∑ p : P, dist o (px p) ^ 2 := by
    calc ∑ l : L, dirClusterNorm o px (Finset.univ.filter fun p : P => p.1 ≤ l.1) ^ 2
        = ∑ l : L, dirClusterNorm o x (lineFinset l) ^ 2 := by
          refine Finset.sum_congr rfl fun l _ => ?_
          dsimp only [lineFinset]
          rw [dirClusterNorm_image_eq o emb hemb_inj px x hx_emb]
      _ = ∑ C ∈ secants, dirClusterNorm o x C ^ 2 := by
          dsimp only [secants, S, lineFinset]
          rw [hsec_eq, Finset.sum_image (fun a _ b _ hab => hline_inj hab)]
      _ ≤ ∑ i ∈ S, ((((secants.filter (fun C => i ∈ C)).card - 1 : ℕ) : ℝ) * dist o (x i) ^ 2) :=
          hE
      _ = ∑ p : P, (((dP - 1 : ℕ) : ℝ) * dist o (px p) ^ 2) := by
          dsimp only [S, secants]
          rw [Finset.sum_image (fun a _ b _ hab => hemb_inj hab)]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [hdeg_eq p, hdP p, hx_emb p]
      _ ≤ ∑ p : P, (dP : ℝ) * dist o (px p) ^ 2 := by
          refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact_mod_cast Nat.sub_le dP 1
      _ = (dP : ℝ) * ∑ p : P, dist o (px p) ^ 2 := (Finset.mul_sum _ _ _).symm
  -- Apply common biregular Cauchy–Schwarz lemma
  refine incidenceEnergyBound_of_clusterNorm_sq_bound
    (le_trans (by decide : 1 ≤ 2) hq_ge2) (fun p l => p.1 ≤ l.1)
    dP (q + 1) (Nat.succ_pos q) hdP hdL hM_pos px ly o ?_
  have hP_pos : (0 : ℝ) < (Fintype.card P : ℝ) := by exact_mod_cast Fintype.card_pos (α := P)
  have hM_real : ((Finset.univ.filter fun pl : P × L => pl.1.1 ≤ pl.2.1).card : ℝ) =
      (Fintype.card P : ℝ) * (dP : ℝ) := by
    rw [hM_card_P]; push_cast; rfl
  rw [hM_real]
  have hrhs : (((q + 1 : ℕ) : ℝ) * ((Fintype.card P : ℝ) * (dP : ℝ)) *
      ((∑ p : P, dist o (px p) ^ 2) / (Fintype.card P : ℝ))) =
      ((q : ℝ) + 1) * ((dP : ℝ) * ∑ p : P, dist o (px p) ^ 2) := by
    push_cast; field_simp [ne_of_gt hP_pos]
  rw [hrhs]
  exact mul_le_mul_of_nonneg_left hK_sum (by positivity)

private lemma from_euclidean (Fq : Type) [Field Fq] [Fintype Fq]
    (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
    (X : Type) [MetricSpace X] [SquaredMidpointSpace X]
    (hEucl :
      let collinear : K × K → K × K → K × K → Prop :=
        fun a b c => (b.1 - a.1) * (c.2 - a.2) = (c.1 - a.1) * (b.2 - a.2)
      let secants : Finset (K × K) → Finset (Finset (K × K)) :=
        fun S => ((S.product S).filter (fun p => p.1 ≠ p.2)).image
          (fun p => S.filter (fun c => collinear p.1 p.2 c))
      ∀ (S : Finset (K × K)), 2 ≤ S.card →
        ∀ (x : K × K → X) (o : X),
          (∀ z : X, ∑ i ∈ S, dist o (x i) ^ 2 ≤ ∑ i ∈ S, dist z (x i) ^ 2) →
          ∑ L ∈ secants S, dirClusterNorm o x L ^ 2 ≤
            ∑ i ∈ S, ((((secants S).filter (fun L => i ∈ L)).card - 1 : ℕ) : ℝ) *
              dist o (x i) ^ 2) :
    IsIncidenceSpace Fq X := by
  refine ⟨?_, ?_⟩
  · intro ℓ hℓ P L px ly
    have : Finite (Submodule Fq (Fin ℓ → Fq)) :=
      Finite.of_injective (SetLike.coe : Submodule Fq (Fin ℓ → Fq) → Set (Fin ℓ → Fq))
        SetLike.coe_injective
    let : Fintype P := Fintype.ofFinite P
    let : Fintype L := Fintype.ofFinite L
    exact part4_I1 Fq K X hEucl ℓ hℓ px ly
  · intro R hR FQ _ _ _ hfin P L inc px ly
    exact part4_I2 Fq K X hEucl R hR FQ hfin px ly

end SimpleOmega94.IncidenceSpace

/-! ## Top-level `solution` matching `SimpleOmega94.incidence_space_from_euclidean` -/

open SimpleOmega94.IncidenceSpace in
theorem solution :
    -- (1) Closure under nonempty closed midpoint-closed subsets
    (∀ (Fq : Type) [Field Fq] [Fintype Fq]
        (X : Type) [MetricSpace X] [SimpleOmega94.SquaredMidpointSpace X],
      SimpleOmega94.IsIncidenceSpace Fq X →
      ∀ (C : Set X), C.Nonempty → IsClosed C →
        (∀ u ∈ C, ∀ v ∈ C, SimpleOmega94.SquaredMidpointSpace.seg u v (1 / 2) ∈ C) →
        ∃ instS : SimpleOmega94.SquaredMidpointSpace C,
          (∀ (u v : C) (s : ℝ), 0 ≤ s → s ≤ 1 →
            (@SimpleOmega94.SquaredMidpointSpace.seg C _ instS u v s).1 =
              SimpleOmega94.SquaredMidpointSpace.seg u.1 v.1 s) ∧
          @SimpleOmega94.IsIncidenceSpace Fq _ _ C _ instS) ∧
    -- (2) Closure under finite weighted ℓ₂-products
    (∀ (Fq : Type) [Field Fq] [Fintype Fq]
        (ι : Type) [Fintype ι] (w : ι → ℝ), (∀ i, 0 < w i) →
      ∀ (X : ι → Type) [∀ i, MetricSpace (X i)] [∀ i, SimpleOmega94.SquaredMidpointSpace (X i)],
        (∀ i, SimpleOmega94.IsIncidenceSpace Fq (X i)) →
        ∀ (instM : MetricSpace (∀ i, X i))
          (instS : @SimpleOmega94.SquaredMidpointSpace (∀ i, X i) instM),
          (∀ f g : ∀ i, X i,
            @dist _ instM.toDist f g ^ 2 = ∑ i, w i * dist (f i) (g i) ^ 2) →
          @SimpleOmega94.IsIncidenceSpace Fq _ _ (∀ i, X i) instM instS) ∧
    -- (3) Closure under pointed ultralimits
    (∀ (Fq : Type) [Field Fq] [Fintype Fq]
        (X : ℕ → Type) [∀ n, MetricSpace (X n)] [∀ n, SimpleOmega94.SquaredMidpointSpace (X n)],
      (∀ n, SimpleOmega94.IsIncidenceSpace Fq (X n)) →
      ∀ (p : ∀ n, X n) (u : Ultrafilter ℕ),
        let B := { x : ∀ n, X n // ∃ M : ℝ, ∀ n, dist (x n) (p n) ≤ M }
        ∀ (Y : Type) (instM : MetricSpace Y) (instS : @SimpleOmega94.SquaredMidpointSpace Y instM)
          (mk : B → Y),
          Function.Surjective mk →
          (∀ x y : B,
            Tendsto (fun n => dist (x.1 n) (y.1 n)) u (𝓝 (@dist Y instM.toDist (mk x) (mk y)))) →
          @SimpleOmega94.IsIncidenceSpace Fq _ _ Y instM instS) ∧
    -- (4) Euclidean point–line incidence inequality ⇒ IsIncidenceSpace
    (∀ (Fq : Type) [Field Fq] [Fintype Fq]
        (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
        (X : Type) [MetricSpace X] [SimpleOmega94.SquaredMidpointSpace X],
      let collinear : K × K → K × K → K × K → Prop :=
        fun a b c => (b.1 - a.1) * (c.2 - a.2) = (c.1 - a.1) * (b.2 - a.2)
      let secants : Finset (K × K) → Finset (Finset (K × K)) :=
        fun S => ((S.product S).filter (fun p => p.1 ≠ p.2)).image
          (fun p => S.filter (fun c => collinear p.1 p.2 c))
      (∀ (S : Finset (K × K)), 2 ≤ S.card →
        ∀ (x : K × K → X) (o : X),
          (∀ z : X, ∑ i ∈ S, dist o (x i) ^ 2 ≤ ∑ i ∈ S, dist z (x i) ^ 2) →
          ∑ L ∈ secants S, SimpleOmega94.dirClusterNorm o x L ^ 2 ≤
            ∑ i ∈ S, ((((secants S).filter (fun L => i ∈ L)).card - 1 : ℕ) : ℝ) *
              dist o (x i) ^ 2) →
      SimpleOmega94.IsIncidenceSpace Fq X) :=
  ⟨fun Fq _ _ X _ _ hX C hC_ne hC_cl hC_mid =>
      closure_subset Fq X hX C hC_ne hC_cl hC_mid,
   fun Fq _ _ ι _ w hw X _ _ hX instM instS hdist =>
      closure_product Fq ι w hw X hX instM instS hdist,
   fun Fq _ _ X _ _ hX p u Y instM instS mk hsurj hdist =>
      closure_ultralimit Fq X hX p u Y instM instS mk hsurj hdist,
   fun Fq _ _ K _ _ _ X _ _ hEucl =>
      from_euclidean Fq K X hEucl⟩

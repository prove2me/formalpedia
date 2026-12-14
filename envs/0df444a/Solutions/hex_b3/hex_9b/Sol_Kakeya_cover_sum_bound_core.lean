-- Prove2me | solution 1 for Kakeya.cover_sum_bound_core
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T14:10:51.963936+00:00
-- url     : https://prove2.me/submissions/515f3b4e-668e-4c80-bce4-165c231d8dfd

/-
Kakeya/Cover.lean

The multi-scale covering argument (the Córdoba route to the planar Kakeya theorem).

The main results of this file are

* `volume_biUnion_closedBall_image_le` and `volume_cthickening_image_le` — a subset of a segment of
  `1`-dimensional length `λ` has an `r`-neighbourhood of area at least `2 r λ`; this converts the
  one-dimensional covering of a Kakeya segment into a lower bound for the area of its intersection
  with a tube;
* `cover_setup` — the scale decomposition of an arbitrary small-diameter countable cover, the
  disjoint refinement into threshold layers `Hs k`, and the one-dimensional coverage inequality
  `3/4 ≤ ∑ k, lam k θ`;
* `cover_sum_bound_core` — the multi-scale counting bound, assembling the discrete operator bound
  of `Kakeya.Operator` with the direction-circle pigeonhole;
* `cover_sum_bound` — the resulting statement consumed by `Kakeya.Hausdorff`: for every `d < 2`
  there is `c ≠ 0` with `∑ₙ (ediam (t n)) ^ d ≥ c` for *every* countable cover `t` of a Kakeya set
  by sets of diameter at most `1/16`.

The final assembly into `dimH E = 2` is in `Kakeya.Main`.
-/

import Mathlib
import Definitions.hex_d1.hex_e5.Def_Kakeya_Hausdorff_Defs
import Definitions.hex_15.hex_8b.Def_Kakeya_Tube_Defs
import Theorems.hex_54.hex_b7.Thm_Kakeya_biUnion_closedBall_seg_subset_tube
import Theorems.hex_6b.hex_bd.Thm_Kakeya_closedBall_subset_Icc
import Theorems.hex_3b.hex_00.Thm_Kakeya_cover_setup
import Theorems.hex_50.hex_9e.Thm_Kakeya_exists_arc
import Theorems.hex_4c.hex_43.Thm_Kakeya_operator_bound
import Theorems.hex_17.hex_5e.Thm_Kakeya_volume_biUnion_closedBall_image_le

open scoped MeasureTheory ENNReal NNReal Topology BigOperators
open MeasureTheory Set Topology Metric Finset

namespace Kakeya

/-! ### Elementary sup-norm computations in `Fin 2 → ℝ` -/



lemma mem_iUnion₂_iff {α ι : Type*} {s : Set ι} {f : ι → Set α} {x : α} :
    x ∈ ⋃ i ∈ s, f i ↔ ∃ i ∈ s, x ∈ f i := by
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨i, hi.1, hi.2⟩
  · rintro ⟨i, hi, hx⟩; exact ⟨i, hi, hx⟩

lemma abs_sub_le_of_mem_Icc {a c : Fin 2 → ℝ} {ρ : ℝ}
    (ha : a ∈ Set.Icc (c - ρ • 1) (c + ρ • 1)) (i : Fin 2) : |a i - c i| ≤ ρ := by
  rw [Set.mem_Icc] at ha
  have h1 := ha.1 i; have h2 := ha.2 i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul,
    mul_one] at h1 h2
  rw [abs_le]; constructor <;> linarith

lemma mem_iUnion₂_finset_iff {α ι : Type*} {s : Finset ι} {f : ι → Set α} {x : α} :
    x ∈ ⋃ i ∈ s, f i ↔ ∃ i ∈ s, x ∈ f i := by
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨i, hi.1, hi.2⟩
  · rintro ⟨i, hi, hx⟩; exact ⟨i, hi, hx⟩

end Kakeya


open scoped MeasureTheory ENNReal NNReal Topology BigOperators
open MeasureTheory Set Topology Metric Finset

open Kakeya

/-! ### Elementary sup-norm computations in `Fin 2 → ℝ` -/



theorem solution (d : ℝ) (hd0 : 0 < d) (hd2 : d < 2)
    (δ : ℝ) (hδpos : 0 < δ) (cw : ℕ → ℝ)
    (hcwpos : ∀ k, 1 ≤ k → 0 < cw k)
    (hcwkey : ∀ k : ℕ, 1 ≤ k → cw k ^ 2 * (2:ℝ) ^ ((k:ℝ) * (2 - d)) / k = δ ^ 2 * k)
    (hcwsum : (∑' k : ℕ, ENNReal.ofReal (cw k)) ≤ 1 / 4)
    {E : Set (Fin 2 → ℝ)} (t : ℕ → Set (Fin 2 → ℝ))
    (hE : ∀ θ : ℝ, ∃ a : Fin 2 → ℝ, seg θ a ⊆ E)
    (hEd : ∀ n, Metric.ediam (t n) ≤ ENNReal.ofReal (1 / 16)) (hcov : E ⊆ ⋃ n, t n) :
    ENNReal.ofReal (δ ^ 2 * (2:ℝ) ^ (-d) / 130000) ≤ ∑' n, (Metric.ediam (t n)) ^ d := by
  classical
  obtain ⟨δs, ρ, u, box, ctr, Jl, Hs, aOf, par, lam, hδspos, hδsdef, hHsempty, hρnn, hρeq,
    hρeqt, hucov, hsubbox, hboxmeas, hboxeq, hboxvol, hmemJ, hJdisj, hseg, hHsmeas, hHsdisj,
    hHsbox, hlamdef, hpareq, hlam⟩ := cover_setup d t hE hEd hcov
  -- ## Step 1: the weighted pigeonhole
  have hpigeon : ∀ s ∈ Set.Ico (0:ℝ) 1, ∃ k : ℕ, 4 ≤ k ∧
      ENNReal.ofReal (cw k) ≤ 2 * lam k (Real.pi * s) := by
    intro s hs
    by_contra hcon
    push_neg at hcon
    have h1 : ∀ k, lam k (Real.pi * s) ≤ ENNReal.ofReal (cw k) / 2 := by
      intro k
      by_cases hk : 4 ≤ k
      · rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num : (2:ℝ≥0∞) ≠ 0))
          (Or.inl (by norm_num : (2:ℝ≥0∞) ≠ ⊤))]
        simpa [mul_comm] using le_of_lt (hcon k hk)
      · have h3 : Hs k = ∅ := hHsempty k (by omega)
        rw [hlamdef k (Real.pi * s), h3, Set.preimage_empty, Set.empty_inter]
        simp
    have h2 : ∑' k, lam k (Real.pi * s) ≤ (∑' k, ENNReal.ofReal (cw k)) / 2 := by
      calc ∑' k, lam k (Real.pi * s) ≤ ∑' k, ENNReal.ofReal (cw k) / 2 :=
            ENNReal.tsum_le_tsum h1
        _ = (∑' k, ENNReal.ofReal (cw k)) / 2 := by
          rw [show (fun k => ENNReal.ofReal (cw k) / 2)
              = (fun k => ENNReal.ofReal (cw k) * (2:ℝ≥0∞)⁻¹) by
            funext k; rw [div_eq_mul_inv]]
          rw [ENNReal.tsum_mul_right, div_eq_mul_inv]
    have h3 := hlam (Real.pi * s)
    have h4 : (3/4 : ℝ≥0∞) ≤ (1/4 : ℝ≥0∞) / 2 := by
      refine h3.trans ?_
      calc ∑' k, lam k (Real.pi * s) ≤ (∑' k, ENNReal.ofReal (cw k)) / 2 := h2
        _ ≤ (1/4) / 2 := ENNReal.div_le_div_right hcwsum 2
    have h34' : ((3:ℝ≥0∞)/4) = ENNReal.ofReal (3/4) := by
      rw [show (3:ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
        show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
        ← ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 4)]
    have h18' : ((1:ℝ≥0∞)/8) = ENNReal.ofReal (1/8) := by
      rw [show (1:ℝ≥0∞) = ENNReal.ofReal 1 by norm_num,
        show (8:ℝ≥0∞) = ENNReal.ofReal 8 by norm_num,
        ← ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 8)]
    have hq : ((1:ℝ≥0∞)/4) = ENNReal.ofReal (1/4) := by
      rw [show (1:ℝ≥0∞) = ENNReal.ofReal 1 by norm_num,
        show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
        ← ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 4)]
    have h82 : ((1:ℝ≥0∞)/4)/2 = ENNReal.ofReal (1/8) := by
      rw [hq, show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2)]
      congr 1
      norm_num
    rw [h34', h82] at h4
    exact absurd h4 (by
      rw [not_le, ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 3/4)]
      norm_num)
  -- ## Step 2: tube data
  set Nk : ℕ → ℕ := fun k => 2 ^ k with hNk
  set hk : ℕ → ℝ := fun k => 4 * δs k with hhk
  have hNkpos : ∀ k, 0 < Nk k := fun k => by rw [hNk]; positivity
  have hNkcast : ∀ k, ((Nk k : ℕ) : ℝ) = (2:ℝ)^k := fun k => by
    rw [hNk]; push_cast; ring
  have hδsinv : ∀ k, δs k = ((Nk k : ℕ) : ℝ)⁻¹ := by
    intro k
    rw [hNkcast, hδsdef, ← inv_pow, one_div]
  have hhkpos : ∀ k, 0 < hk k := fun k => by rw [hhk]; linarith [hδspos k]
  have hhk4 : ∀ k, 4 ≤ k → hk k ≤ 1/4 := by
    intro k hk4
    have h1 : (16:ℝ) ≤ (2:ℝ)^k := by
      calc (16:ℝ) = (2:ℝ)^4 := by norm_num
        _ ≤ (2:ℝ)^k := pow_le_pow_right₀ (by norm_num) hk4
    have h2 : ((1:ℝ)/2)^k = ((2:ℝ)^k)⁻¹ := by rw [one_div, inv_pow]
    simp only [hhk, hδsdef]
    rw [h2, mul_inv_le_iff₀ (by positivity : (0:ℝ) < (2:ℝ)^k)]
    linarith
  have hπ : ∀ k, 4 ≤ k → Real.pi / (Nk k) ≤ hk k := by
    intro k hk4
    simp only [hhk, hδsdef, hNkcast]
    have h2 : ((1:ℝ)/2)^k = ((2:ℝ)^k)⁻¹ := by rw [one_div, inv_pow]
    rw [h2, div_eq_mul_inv]
    have h1 : (0:ℝ) < ((2:ℝ)^k)⁻¹ := by positivity
    have h3 : Real.pi ≤ 4 := Real.pi_le_four
    nlinarith [h1, h3]
  have hmul2 : ∀ x : ℝ≥0∞, x ≠ ⊤ → 2 * (x / 2) = x := by
    intro x hx
    rw [div_eq_mul_inv, ← mul_assoc, mul_comm (2:ℝ≥0∞) x, mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num : (2:ℝ≥0∞) ≠ ⊤),
      mul_one]
  set Arc : (k : ℕ) → Fin (Nk k) → Set ℝ :=
    fun k i => Set.Ico ((i:ℝ)/Nk k) (((i:ℝ)+1)/Nk k) with hArc
  have hArcvol : ∀ k (i : Fin (Nk k)),
      volume (Arc k i) = ENNReal.ofReal (((Nk k : ℕ) : ℝ)⁻¹) := by
    intro k i
    rw [hArc, Real.volume_Ico]
    congr 1
    have hN : ((Nk k : ℕ) : ℝ) ≠ 0 := by positivity
    rw [show ((i:ℝ)+1)/Nk k - (i:ℝ)/Nk k = ((Nk k : ℕ) : ℝ)⁻¹ by
      field_simp; ring]
  set aCtr : (k : ℕ) → Fin (Nk k) → Fin 2 → ℝ := fun k i =>
    if h : ∃ s ∈ Arc k i, ENNReal.ofReal (cw k) ≤ 2 * lam k (Real.pi * s)
    then aOf (Real.pi * Classical.choose h) else 0 with haCtr
  set Fk : ℕ → Set (Fin 2 → ℝ) := fun k =>
    ⋃ n ∈ Jl k, Set.Icc (ctr n - (ρ n + hk k) • 1) (ctr n + (ρ n + hk k) • 1) with hFk
  have hFkmeas : ∀ k, MeasurableSet (Fk k) := by
    intro k
    rw [hFk]
    exact MeasurableSet.biUnion (Set.countable_univ.mono (Set.subset_univ _))
      (fun n _ => measurableSet_Icc)
  set goodp : (k : ℕ) → Fin (Nk k) → Prop := fun k i =>
    ENNReal.ofReal (cw k * δs k)
      ≤ volume (tube (hk k) (Real.pi * (i:ℝ) / Nk k) (aCtr k i) ∩ Fk k) with hgoodp
  set good : (k : ℕ) → Finset (Fin (Nk k)) := fun k =>
    if 4 ≤ k then ((Finset.univ : Finset (Fin (Nk k))).filter (goodp k)) else ∅ with hgood
  have hgoodmem_iff : ∀ k (i : Fin (Nk k)), 4 ≤ k → (i ∈ good k ↔ goodp k i) := by
    intro k i hk4
    rw [hgood]
    simp only [hk4, if_true, Finset.mem_filter, Finset.mem_univ, true_and, hgoodp]
  -- ## Step 3: the tube estimate
  have hgoodmem : ∀ k, 4 ≤ k → ∀ i : Fin (Nk k),
      (∃ s ∈ Arc k i, ENNReal.ofReal (cw k) ≤ 2 * lam k (Real.pi * s)) → i ∈ good k := by
    intro k hk4 i hi
    rw [hgoodmem_iff k i hk4]
    simp only [hgoodp]
    set s' := Classical.choose hi with hs'def
    have hs'A : s' ∈ Arc k i := (Classical.choose_spec hi).1
    have hs' : ENNReal.ofReal (cw k) ≤ 2 * lam k (Real.pi * s') := (Classical.choose_spec hi).2
    have haCtr_eq : aCtr k i = aOf (Real.pi * s') := by
      rw [haCtr]
      simp only [dif_pos hi, hs'def]
    set A : Set ℝ := par (Real.pi * s') ⁻¹' (Hs k) ∩ Set.Icc (-(3/8:ℝ)) (3/8) with hA
    have hAvol : volume A = lam k (Real.pi * s') := by rw [hA, ← hlamdef]
    have hAlam : ENNReal.ofReal (cw k) / 2 ≤ volume A := by
      rw [hAvol, ENNReal.div_le_iff_le_mul (Or.inl (by norm_num : (2:ℝ≥0∞) ≠ 0))
        (Or.inl (by norm_num : (2:ℝ≥0∞) ≠ ⊤))]
      simpa [mul_comm] using hs'
    have hsarc : |Real.pi * s' - Real.pi * (i:ℝ) / Nk k| ≤ hk k := by
      have h1 : |s' - (i:ℝ)/Nk k| ≤ ((Nk k : ℕ) : ℝ)⁻¹ := by
        rw [Set.mem_Ico] at hs'A
        have hN : (0:ℝ) < ((Nk k : ℕ) : ℝ) := by positivity
        have h2 : ((i:ℝ)+1)/Nk k = (i:ℝ)/Nk k + ((Nk k : ℕ) : ℝ)⁻¹ := by
          rw [add_div, one_div]
        rw [h2] at hs'A
        rw [abs_le]
        constructor <;> linarith [hs'A.1, hs'A.2, inv_pos.mpr hN]
      calc |Real.pi * s' - Real.pi * (i:ℝ) / Nk k|
          = Real.pi * |s' - (i:ℝ)/Nk k| := by
            rw [show Real.pi * s' - Real.pi * (i:ℝ)/Nk k
                = Real.pi * (s' - (i:ℝ)/Nk k) by ring, abs_mul,
              abs_of_nonneg Real.pi_pos.le]
        _ ≤ Real.pi * ((Nk k : ℕ) : ℝ)⁻¹ := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
        _ = Real.pi / Nk k := by ring
        _ ≤ hk k := hπ k hk4
    have hA8 : A ⊆ Set.Icc (-(3/8:ℝ)) (3/8) := fun x hx => by rw [hA] at hx; exact hx.2
    have hSvol := volume_biUnion_closedBall_image_le (Real.pi * s') (aOf (Real.pi * s')) A
      (hk k / 4)
    have hsub1 : (⋃ x ∈ A,
          Metric.closedBall (aOf (Real.pi * s') + x • dirFi2 (Real.pi * s')) (hk k / 4))
        ⊆ tube (hk k) (Real.pi * (i:ℝ) / Nk k) (aOf (Real.pi * s')) :=
      biUnion_closedBall_seg_subset_tube (aOf (Real.pi * s')) (hhkpos k) (hhk4 k hk4) hsarc hA8
    have hsub2 : (⋃ x ∈ A,
          Metric.closedBall (aOf (Real.pi * s') + x • dirFi2 (Real.pi * s')) (hk k / 4))
        ⊆ Fk k := by
      intro y hy
      simp only [Set.mem_iUnion, exists_prop] at hy
      obtain ⟨x, hxA, hyx⟩ := hy
      rw [Metric.mem_closedBall] at hyx
      have hxH : par (Real.pi * s') x ∈ Hs k := by rw [hA] at hxA; exact hxA.1
      obtain ⟨n, hnJ, hnx⟩ : ∃ n ∈ Jl k, par (Real.pi * s') x ∈ box n := by
        have h := hHsbox k hxH
        rw [mem_iUnion₂_iff] at h
        exact h
      have hx2 : aOf (Real.pi * s') + x • dirFi2 (Real.pi * s')
          ∈ Set.Icc (ctr n - ρ n • 1) (ctr n + ρ n • 1) := by
        rw [← hboxeq n]
        simpa only [hpareq] using hnx
      rw [hFk, mem_iUnion₂_iff]
      exact ⟨n, hnJ, closedBall_subset_Icc (hhkpos k)
        (fun i => abs_sub_le_of_mem_Icc hx2 i) y (by simpa only [hpareq] using hyx)⟩
    have htube : ENNReal.ofReal (cw k * δs k)
        ≤ volume (tube (hk k) (Real.pi * (i:ℝ) / Nk k) (aCtr k i) ∩ Fk k) := by
      rw [haCtr_eq]
      have hδ4 : hk k / 4 = δs k := by rw [hhk]; ring
      have hstep : 2 * ENNReal.ofReal (hk k / 4) * (ENNReal.ofReal (cw k) / 2)
          = ENNReal.ofReal (cw k * δs k) := by
        rw [hδ4, mul_comm (2:ℝ≥0∞) (ENNReal.ofReal (δs k)), mul_assoc,
          hmul2 _ ENNReal.ofReal_ne_top,
          ← ENNReal.ofReal_mul (le_of_lt (hδspos k)), mul_comm (δs k) (cw k)]
      rw [← hstep]
      refine (mul_le_mul_of_nonneg_left hAlam bot_le).trans ?_
      exact hSvol.trans (measure_mono fun y hy => ⟨hsub1 hy, hsub2 hy⟩)
    exact htube
  -- ## Step 4: the operator bound
  have hop : ∀ k, 4 ≤ k → ((good k).card : ℝ≥0∞) * (ENNReal.ofReal (cw k * δs k))^2
      ≤ ENNReal.ofReal (1300 * (k:ℝ) * δs k) * volume (Fk k) := by
    intro k hk4
    have h1 : ((good k).card : ℝ≥0∞) * (ENNReal.ofReal (cw k * δs k))^2
        = ∑ i ∈ good k, (ENNReal.ofReal (cw k * δs k))^2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [h1]
    have h2 : ∀ i ∈ good k, (ENNReal.ofReal (cw k * δs k))^2
        ≤ (volume (tube (hk k) (Real.pi*(i:ℝ)/Nk k) (aCtr k i) ∩ Fk k))^2 := by
      intro i hi
      have h3 : ENNReal.ofReal (cw k * δs k)
          ≤ volume (tube (hk k) (Real.pi*(i:ℝ)/Nk k) (aCtr k i) ∩ Fk k) := by
        have h4 : goodp k i := (hgoodmem_iff k i hk4).mp hi
        simpa only [hgoodp] using h4
      exact pow_le_pow_left' h3 2
    refine (Finset.sum_le_sum h2).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (good k))
      (fun i _ _ => bot_le)).trans ?_
    refine (operator_bound (hNkpos k) (hhkpos k) (aCtr k) (Fk k) (hFkmeas k)).trans ?_
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le
    simp only [hhk, hδsinv k, hNkcast k]
    have h1 : (0:ℝ) < (2:ℝ)^k := by positivity
    have hk1 : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    rw [show Real.log ((2:ℝ)^k) = (k:ℝ) * Real.log 2 by rw [Real.log_pow]]
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    field_simp
    nlinarith [h1, hk1, hlog2]
  -- ## Step 5: bounding the volume of `Fk`
  have hFbound : ∀ k, volume (Fk k)
      ≤ ENNReal.ofReal (100 * δs k ^ 2) * ((ENat.card ↥(Jl k) : ℕ∞) : ℝ≥0∞) := by
    intro k
    have h1 : volume (Fk k)
        ≤ ∑' n : ↥(Jl k), volume (Set.Icc (ctr (n:ℕ) - (ρ (n:ℕ) + hk k) • 1)
            (ctr (n:ℕ) + (ρ (n:ℕ) + hk k) • 1)) := by
      rw [hFk]
      simp only []
      rw [show (⋃ n ∈ Jl k, Set.Icc (ctr n - (ρ n + hk k) • 1) (ctr n + (ρ n + hk k) • 1))
          = ⋃ n : ↥(Jl k), Set.Icc (ctr (n:ℕ) - (ρ (n:ℕ) + hk k) • 1)
              (ctr (n:ℕ) + (ρ (n:ℕ) + hk k) • 1) by
        ext x
        constructor
        · intro hx
          rw [mem_iUnion₂_iff] at hx
          obtain ⟨n, hn, hxn⟩ := hx
          exact Set.mem_iUnion.mpr ⟨⟨n, hn⟩, hxn⟩
        · intro hx
          rw [Set.mem_iUnion] at hx
          obtain ⟨n, hxn⟩ := hx
          rw [mem_iUnion₂_iff]
          exact ⟨n.val, n.property, hxn⟩]
      exact measure_iUnion_le _
    refine h1.trans ?_
    have h2 : ∀ n : ↥(Jl k), volume (Set.Icc (ctr (n:ℕ) - (ρ (n:ℕ) + hk k) • 1)
        (ctr (n:ℕ) + (ρ (n:ℕ) + hk k) • 1)) ≤ ENNReal.ofReal (100 * δs k ^ 2) := by
      intro n
      have hnJ : (n : ℕ) ∈ Jl k := n.2
      have hρk : ρ (n:ℕ) ≤ δs k := ((hmemJ k (n:ℕ)).mp hnJ).2
      have h2a : (2 * (ρ (n:ℕ) + hk k)) ^ 2 ≤ 100 * δs k ^ 2 := by
        rw [hhk] at *
        nlinarith [hρk, hδspos k, hρnn (n:ℕ)]
      calc volume (Set.Icc (ctr (n:ℕ) - (ρ (n:ℕ) + hk k) • 1)
              (ctr (n:ℕ) + (ρ (n:ℕ) + hk k) • 1))
          = ENNReal.ofReal ((2 * (ρ (n:ℕ) + hk k)) ^ 2) := by
            rw [Real.volume_Icc_pi, Fin.prod_univ_two]
            simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul,
              mul_one]
            rw [show ctr (n:ℕ) 0 + (ρ (n:ℕ) + hk k) - (ctr (n:ℕ) 0 - (ρ (n:ℕ) + hk k))
                  = 2 * (ρ (n:ℕ) + hk k) by ring,
              show ctr (n:ℕ) 1 + (ρ (n:ℕ) + hk k) - (ctr (n:ℕ) 1 - (ρ (n:ℕ) + hk k))
                  = 2 * (ρ (n:ℕ) + hk k) by ring,
              ← ENNReal.ofReal_mul (by linarith [hρnn (n:ℕ), hhkpos k]), sq]
        _ ≤ ENNReal.ofReal (100 * δs k ^ 2) := ENNReal.ofReal_le_ofReal h2a
    calc ∑' n : ↥(Jl k), volume (Set.Icc (ctr (n:ℕ) - (ρ (n:ℕ) + hk k) • 1)
            (ctr (n:ℕ) + (ρ (n:ℕ) + hk k) • 1))
        ≤ ∑' n : ↥(Jl k), ENNReal.ofReal (100 * δs k ^ 2) := ENNReal.tsum_le_tsum h2
      _ = ENNReal.ofReal (100 * δs k ^ 2) * ((ENat.card ↥(Jl k) : ℕ∞) : ℝ≥0∞) := by
          rw [ENNReal.tsum_const]
          ring
  -- ## Step 6: the per-scale bound on the cover sum
  have hJk : ∀ k, 4 ≤ k → ((good k).card : ℝ≥0∞) * ENNReal.ofReal (cw k ^ 2 * δs k ^ 2)
        / ENNReal.ofReal (130000 * (k:ℝ) * δs k ^ 3) * ENNReal.ofReal ((δs (k+1)) ^ d)
      ≤ ∑' n : ↥(Jl k), (Metric.ediam (u n)) ^ d := by
    intro k hk4
    have hA : ((good k).card : ℝ≥0∞) * (ENNReal.ofReal (cw k * δs k))^2
        ≤ ENNReal.ofReal (130000 * (k:ℝ) * δs k ^ 3) * ((ENat.card ↥(Jl k) : ℕ∞) : ℝ≥0∞) := by
      have h2 := (hop k hk4).trans (mul_le_mul_of_nonneg_left (hFbound k) bot_le)
      refine h2.trans (le_of_eq ?_)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by norm_num)
        (Nat.cast_nonneg k)) (le_of_lt (hδspos k)))]
      congr 1
      ring
    have hsq : ((good k).card : ℝ≥0∞) * ENNReal.ofReal (cw k ^ 2 * δs k ^ 2)
        = ((good k).card : ℝ≥0∞) * (ENNReal.ofReal (cw k * δs k))^2 := by
      have h1 : (ENNReal.ofReal (cw k * δs k))^2
          = ENNReal.ofReal ((cw k * δs k)^2) := by
        rw [sq, ← ENNReal.ofReal_mul (mul_nonneg (le_of_lt (hcwpos k (by omega)))
          (le_of_lt (hδspos k)))]
        congr 1
        ring
      rw [h1, show (cw k * δs k)^2 = cw k^2 * δs k^2 by ring]
    have hD : ((good k).card : ℝ≥0∞) * ENNReal.ofReal (cw k ^ 2 * δs k ^ 2)
        / ENNReal.ofReal (130000 * (k:ℝ) * δs k ^ 3)
        ≤ ((ENat.card ↥(Jl k) : ℕ∞) : ℝ≥0∞) := by
      rw [ENNReal.div_le_iff_le_mul
        (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr (mul_pos (mul_pos (by norm_num)
          (by exact_mod_cast (by omega : 0 < k))) (pow_pos (hδspos k) 3)))))
        (Or.inl ENNReal.ofReal_ne_top)]
      rw [hsq]
      exact hA.trans_eq (mul_comm _ _)
    have h3 : ∀ n : ↥(Jl k), ENNReal.ofReal ((δs (k+1)) ^ d) ≤ (Metric.ediam (u n)) ^ d := by
      intro n
      have hnJ : (n : ℕ) ∈ Jl k := n.2
      have h4 : δs (k+1) ≤ ρ (n:ℕ) := le_of_lt ((hmemJ k (n:ℕ)).mp hnJ).1
      rw [hρeq (n:ℕ), ENNReal.ofReal_rpow_of_nonneg (hρnn (n:ℕ)) (le_of_lt hd0)]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (le_of_lt (hδspos (k+1))) h4
        (le_of_lt hd0))
    refine (mul_le_mul_of_nonneg_right hD bot_le).trans ?_
    calc (((ENat.card ↥(Jl k) : ℕ∞) : ℝ≥0∞)) * ENNReal.ofReal ((δs (k+1)) ^ d)
        = ∑' _ : ↥(Jl k), ENNReal.ofReal ((δs (k+1)) ^ d) := by rw [ENNReal.tsum_const]
      _ ≤ ∑' n : ↥(Jl k), (Metric.ediam (u n)) ^ d := ENNReal.tsum_le_tsum h3
  -- ## Step 7: the counting of directions
  have hARCdisj : ∀ k (i j : Fin (Nk k)), i ≠ j → Disjoint (Arc k i) (Arc k j) := by
    intro k i j hij
    rw [hArc, Set.disjoint_left]
    intro s hs hs'
    rw [Set.mem_Ico] at hs hs'
    have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
    have hN : (0:ℝ) < ((Nk k : ℕ) : ℝ) := by positivity
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 : ((i:ℝ)+1)/Nk k ≤ (j:ℝ)/Nk k := by
        rw [div_le_div_iff_of_pos_right hN]
        exact_mod_cast (by omega : (i:ℕ) + 1 ≤ (j:ℕ))
      linarith [hs.2, hs'.1]
    · have h1 : ((j:ℝ)+1)/Nk k ≤ (i:ℝ)/Nk k := by
        rw [div_le_div_iff_of_pos_right hN]
        exact_mod_cast (by omega : (j:ℕ) + 1 ≤ (i:ℕ))
      linarith [hs'.2, hs.1]
  have hcount : 1 ≤ ∑' k, ((good k).card : ℝ≥0∞) * ENNReal.ofReal (((Nk k : ℕ) : ℝ)⁻¹) := by
    have h1 : Set.Ico (0:ℝ) 1 ⊆ ⋃ k, ⋃ i ∈ good k, Arc k i := by
      intro s hs
      obtain ⟨k, hk4, hgood'⟩ := hpigeon s hs
      obtain ⟨i, hi⟩ := exists_arc (Nk k) (hNkpos k) s hs
      rw [Set.mem_iUnion]
      refine ⟨k, ?_⟩
      rw [mem_iUnion₂_finset_iff]
      exact ⟨i, hgoodmem k hk4 i ⟨s, hi, hgood'⟩, hi⟩
    have h2 : volume (Set.Ico (0:ℝ) 1)
        ≤ volume (⋃ k, ⋃ i ∈ good k, Arc k i) := measure_mono h1
    have h3 : volume (Set.Ico (0:ℝ) 1) = 1 := by rw [Real.volume_Ico]; norm_num
    rw [h3] at h2
    refine h2.trans ((measure_iUnion_le _).trans ?_)
    refine ENNReal.tsum_le_tsum fun k => ?_
    have h4 : volume (⋃ i ∈ good k, Arc k i) = ∑ i ∈ good k, volume (Arc k i) :=
      measure_biUnion_finset (fun i _ j _ hij => hARCdisj k i j hij)
        (fun i _ => measurableSet_Ico)
    rw [h4, Finset.sum_congr rfl (fun i _ => hArcvol k i), Finset.sum_const, nsmul_eq_mul]
  -- ## Step 8: assembly
  have hdisj : ∑' k, (∑' n : ↥(Jl k), (Metric.ediam (u n)) ^ d)
      ≤ ∑' n, (Metric.ediam (u n)) ^ d := by
    rw [← ENNReal.tsum_biUnion (f := fun n : ℕ => (Metric.ediam (u n)) ^ d)
      (t := Jl) (fun i _ j _ hij => hJdisj i j hij)]
    rw [show (∑' x : ↥(⋃ k, Jl k), (Metric.ediam (u (x : ℕ))) ^ d)
        = ∑' n : ℕ, (⋃ k, Jl k).indicator (fun n => (Metric.ediam (u n)) ^ d) n from
      tsum_subtype (⋃ k, Jl k) (fun n => (Metric.ediam (u n)) ^ d)]
    exact ENNReal.tsum_le_tsum fun n => Set.indicator_le_self _ _ n
  have hpow2 : ∀ (m : ℕ), ((1:ℝ)/2)^m = (2:ℝ)^(-(m:ℝ)) := by
    intro m
    rw [one_div, inv_pow, ← Real.rpow_natCast (2:ℝ) m, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  have hval : ∀ k : ℕ, 4 ≤ k → cw k ^ 2 * δs k ^ 2 * (δs (k+1)) ^ d
      / (130000 * (k:ℝ) * δs k ^ 3)
      = δ ^ 2 * (2:ℝ)^(-d) / 130000 * (k:ℝ) * (2:ℝ)^(-(k:ℝ)) := by
    intro k hk4
    have hk0 : (0:ℝ) < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
    have h1 : cw k ^ 2 = δ ^ 2 * (k:ℝ) ^ 2 * (2:ℝ)^(-((k:ℝ)*(2-d))) := by
      have h3 : (0:ℝ) < (2:ℝ)^((k:ℝ)*(2-d)) := by positivity
      have h5 : cw k ^ 2 * (2:ℝ)^((k:ℝ)*(2-d)) = δ ^ 2 * ((k:ℝ) * (k:ℝ)) := by
        have h2 := hcwkey k (by omega : 1 ≤ k)
        field_simp at h2
        linarith [h2]
      calc cw k ^ 2 = cw k ^ 2 * (2:ℝ)^((k:ℝ)*(2-d)) / (2:ℝ)^((k:ℝ)*(2-d)) := by
              rw [mul_div_cancel_right₀ _ (ne_of_gt h3)]
        _ = δ ^ 2 * ((k:ℝ) * (k:ℝ)) / (2:ℝ)^((k:ℝ)*(2-d)) := by rw [h5]
        _ = δ ^ 2 * (k:ℝ) ^ 2 * (2:ℝ)^(-((k:ℝ)*(2-d))) := by
              rw [div_eq_mul_inv, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]; ring
    have h4 : δs k = (2:ℝ)^(-(k:ℝ)) := by rw [hδsdef]; exact hpow2 k
    have h5 : (δs (k+1)) ^ d = (2:ℝ)^(-((k:ℝ)+1)*d) := by
      rw [hδsdef, hpow2 (k+1), ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      congr 1
      push_cast
      ring
    have h6 : ((2:ℝ)^(-(k:ℝ)))^2 = (2:ℝ)^(-2*(k:ℝ)) := by
      rw [← Real.rpow_natCast ((2:ℝ)^(-(k:ℝ))) 2, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      congr 1
      ring
    have h7 : ((2:ℝ)^(-(k:ℝ)))^3 = (2:ℝ)^(-3*(k:ℝ)) := by
      rw [← Real.rpow_natCast ((2:ℝ)^(-(k:ℝ))) 3, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      congr 1
      ring
    rw [h1, h4, h5, h6, h7]
    rw [show δ ^ 2 * (k:ℝ) ^ 2 * (2:ℝ)^(-((k:ℝ)*(2-d))) * (2:ℝ)^(-2*(k:ℝ))
          * (2:ℝ)^(-((k:ℝ)+1)*d) / (130000 * (k:ℝ) * (2:ℝ)^(-3*(k:ℝ)))
        = (δ ^ 2 * (k:ℝ) ^ 2 / (130000 * (k:ℝ)))
          * ((2:ℝ)^(-((k:ℝ)*(2-d))) * (2:ℝ)^(-2*(k:ℝ)) * (2:ℝ)^(-((k:ℝ)+1)*d)
            / (2:ℝ)^(-3*(k:ℝ))) by ring]
    rw [show (2:ℝ)^(-((k:ℝ)*(2-d))) * (2:ℝ)^(-2*(k:ℝ)) * (2:ℝ)^(-((k:ℝ)+1)*d)
          / (2:ℝ)^(-3*(k:ℝ)) = (2:ℝ)^(-d) * (2:ℝ)^(-(k:ℝ)) by
      rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0:ℝ) < 2), ← Real.rpow_add (by norm_num : (0:ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0:ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      congr 1
      ring]
    field_simp

  have hNinv : ∀ k, (((Nk k : ℕ) : ℝ)⁻¹) = (2:ℝ)^(-(k:ℝ)) := fun k =>
    (hδsinv k).symm.trans (by rw [hδsdef]; exact hpow2 k)
  have hcount' : 1 ≤ ∑' k, ((good k).card : ℝ≥0∞) * ENNReal.ofReal ((2:ℝ)^(-(k:ℝ))) := by
    refine hcount.trans (le_of_eq ?_)
    exact tsum_congr fun k => by rw [hNinv k]
  have hkeyC : ∀ k, ((good k).card : ℝ≥0∞) * ENNReal.ofReal (δ ^ 2 * (2:ℝ)^(-d) / 130000)
      * ENNReal.ofReal ((2:ℝ)^(-(k:ℝ)))
      ≤ ∑' n : ↥(Jl k), (Metric.ediam (u n)) ^ d := by
    intro k
    by_cases hk4 : 4 ≤ k
    · have hpos : (0:ℝ) < 130000 * (k:ℝ) * δs k ^ 3 :=
        mul_pos (mul_pos (by norm_num) (by exact_mod_cast (by omega : 0 < k))) (pow_pos (hδspos k) 3)
      have hw : (0:ℝ) ≤ cw k ^ 2 * δs k ^ 2 := by positivity
      have hconv : ENNReal.ofReal (cw k ^ 2 * δs k ^ 2)
            / ENNReal.ofReal (130000 * (k:ℝ) * δs k ^ 3) * ENNReal.ofReal ((δs (k+1)) ^ d)
          = ENNReal.ofReal (cw k ^ 2 * δs k ^ 2 * (δs (k+1)) ^ d
              / (130000 * (k:ℝ) * δs k ^ 3)) := by
        rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos hpos, ← ENNReal.ofReal_mul hw,
          ← ENNReal.ofReal_mul (mul_nonneg hw (inv_nonneg.mpr hpos.le))]
        congr 1
        ring
      have h3 : ENNReal.ofReal (δ ^ 2 * (2:ℝ)^(-d) / 130000) * ENNReal.ofReal ((2:ℝ)^(-(k:ℝ)))
          ≤ ENNReal.ofReal (cw k ^ 2 * δs k ^ 2 * (δs (k+1)) ^ d
              / (130000 * (k:ℝ) * δs k ^ 3)) := by
        rw [← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ δ ^ 2 * (2:ℝ)^(-d) / 130000),
          hval k hk4]
        refine ENNReal.ofReal_le_ofReal ?_
        have hk1 : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        have hC : (0:ℝ) ≤ δ ^ 2 * (2:ℝ)^(-d) / 130000 := by positivity
        have h2k : (0:ℝ) < (2:ℝ)^(-(k:ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
        have hCk : (0:ℝ) ≤ δ ^ 2 * (2:ℝ)^(-d) / 130000 * (2:ℝ)^(-(k:ℝ)) := mul_nonneg hC h2k.le
        calc δ ^ 2 * (2:ℝ)^(-d) / 130000 * (2:ℝ)^(-(k:ℝ))
            = (δ ^ 2 * (2:ℝ)^(-d) / 130000 * (2:ℝ)^(-(k:ℝ))) * 1 := (mul_one _).symm
          _ ≤ (δ ^ 2 * (2:ℝ)^(-d) / 130000 * (2:ℝ)^(-(k:ℝ))) * (k:ℝ) :=
              mul_le_mul_of_nonneg_left hk1 hCk
          _ = δ ^ 2 * (2:ℝ)^(-d) / 130000 * (k:ℝ) * (2:ℝ)^(-(k:ℝ)) := by ring
      calc ((good k).card : ℝ≥0∞) * ENNReal.ofReal (δ ^ 2 * (2:ℝ)^(-d) / 130000)
            * ENNReal.ofReal ((2:ℝ)^(-(k:ℝ)))
          = ((good k).card : ℝ≥0∞) * (ENNReal.ofReal (δ ^ 2 * (2:ℝ)^(-d) / 130000)
              * ENNReal.ofReal ((2:ℝ)^(-(k:ℝ)))) := by ring
        _ ≤ ((good k).card : ℝ≥0∞) * (ENNReal.ofReal (cw k ^ 2 * δs k ^ 2)
              / ENNReal.ofReal (130000 * (k:ℝ) * δs k ^ 3) * ENNReal.ofReal ((δs (k+1)) ^ d)) :=
            mul_le_mul_of_nonneg_left (h3.trans (le_of_eq hconv.symm)) bot_le
        _ = ((good k).card : ℝ≥0∞) * ENNReal.ofReal (cw k ^ 2 * δs k ^ 2)
              / ENNReal.ofReal (130000 * (k:ℝ) * δs k ^ 3) * ENNReal.ofReal ((δs (k+1)) ^ d) := by
            simp only [div_eq_mul_inv]; ring
        _ ≤ ∑' n : ↥(Jl k), (Metric.ediam (u n)) ^ d := hJk k hk4
    · rw [show good k = ∅ from by rw [hgood]; simp [hk4]]
      simp
  have hfinal : ENNReal.ofReal (δ ^ 2 * (2:ℝ)^(-d) / 130000)
      ≤ ∑' n, (Metric.ediam (u n)) ^ d := by
    calc ENNReal.ofReal (δ ^ 2 * (2:ℝ)^(-d) / 130000)
        = ENNReal.ofReal (δ ^ 2 * (2:ℝ)^(-d) / 130000) * 1 := (mul_one _).symm
      _ ≤ ENNReal.ofReal (δ ^ 2 * (2:ℝ)^(-d) / 130000)
            * ∑' k, ((good k).card : ℝ≥0∞) * ENNReal.ofReal ((2:ℝ)^(-(k:ℝ))) :=
          mul_le_mul_of_nonneg_left hcount' bot_le
      _ = ∑' k, ENNReal.ofReal (δ ^ 2 * (2:ℝ)^(-d) / 130000)
            * (((good k).card : ℝ≥0∞) * ENNReal.ofReal ((2:ℝ)^(-(k:ℝ)))) := by
          rw [ENNReal.tsum_mul_left]
      _ = ∑' k, ((good k).card : ℝ≥0∞) * ENNReal.ofReal (δ ^ 2 * (2:ℝ)^(-d) / 130000)
            * ENNReal.ofReal ((2:ℝ)^(-(k:ℝ))) := by
          refine tsum_congr fun k => by ring
      _ ≤ ∑' k, ∑' n : ↥(Jl k), (Metric.ediam (u n)) ^ d := ENNReal.tsum_le_tsum hkeyC
      _ ≤ ∑' n, (Metric.ediam (u n)) ^ d := hdisj
  rw [← show (∑' n, (Metric.ediam (u n)) ^ d) = ∑' n, (Metric.ediam (t n)) ^ d from
    tsum_congr fun n => by rw [hρeq n, hρeqt n]]
  exact hfinal

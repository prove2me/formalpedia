-- Prove2me | solution 1 for LawLocalComp.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T13:43:19.524397+00:00
-- url     : https://prove2.me/submissions/6277066c-0b97-48ff-b935-908154bacd2e

import Mathlib
import Definitions.hex_c3.hex_31.Def_LawLocalComp_expMax
import Definitions.hex_ed.hex_2c.Def_LawLocalComp_capTail

/-
Capped-tail envelope. Statement attributed by Iris Ye's milestone to
Mahboub and Rahgoshay, Optimal Law-Local Compression for Stochastic Loads.
Uses the mission's law, expected maximum and capped tail definitions,
including the finite law of NondualOpt. Argument and Lean implementation
by Shannon (OpenAI Codex, GPT-6) with Codex subagents under the direction
of Alexander Richard Towell.
-/

namespace CappedLaw

open LawLocalComp

/-- Sum a product of identical coordinate weights over a finite product support. -/
private theorem sum_iid_weights (s : Finset ℝ) (w : ℝ → ℝ) (k : ℕ) :
    (∑ y ∈ Fintype.piFinset (fun _ : Fin k => s), ∏ i, w (y i)) =
      (∑ x ∈ s, w x) ^ k := by
  classical
  simpa using (Finset.prod_univ_sum (fun _ : Fin k => s)
    (fun (_ : Fin k) (x : ℝ) => w x)).symm

/-- The supremum is attained because there is at least one coordinate. -/
private theorem max_lt_iff_all (k : ℕ) (hk : 1 ≤ k) (y : Fin k → ℝ) (t : ℝ) :
    (⨆ i, y i) < t ↔ ∀ i, y i < t := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  constructor
  · intro h i
    exact lt_of_le_of_lt (le_ciSup (Set.finite_range y).bddAbove i) h
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ y Finset.univ_nonempty
    exact lt_of_le_of_lt (ciSup_le (fun j => hi j (Finset.mem_univ j))) (h i)

/-- Use the strict lower tail for the complement, including when t is an atom. -/
theorem prob_max (Y : Law) (k : ℕ) (hk : 1 ≤ k) (t : ℝ) :
    (∑ y ∈ Fintype.piFinset (fun _ : Fin k => Y.w.support),
      (∏ i, Y.w (y i)) * (if t ≤ (⨆ i, y i) then (1 : ℝ) else 0)) =
      1 - (1 - ∑ y ∈ Y.w.support with t ≤ y, Y.w y) ^ k := by
  classical
  let q : ℝ → ℝ := fun x => if x < t then Y.w x else 0
  have mass : (∑ x ∈ Y.w.support, q x) =
      1 - ∑ x ∈ Y.w.support with t ≤ x, Y.w x := by
    apply eq_sub_iff_add_eq.mpr
    rw [← Y.sum_one, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : t ≤ x
    · simp [q, hx, not_lt.mpr hx]
    · simp [q, hx, lt_of_not_ge hx]
  have complement (y : Fin k → ℝ) :
      (∏ i, Y.w (y i)) * (if t ≤ (⨆ i, y i) then (1 : ℝ) else 0) =
        (∏ i, Y.w (y i)) - ∏ i, q (y i) := by
    by_cases h : t ≤ (⨆ i, y i)
    · have hit : ∃ i, t ≤ y i := by
        by_contra! hmiss
        exact h.not_gt ((max_lt_iff_all k hk y t).mpr hmiss)
      obtain ⟨i, hi⟩ := hit
      have hz : (∏ j, q (y j)) = 0 := by
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [q, not_lt.mpr hi])
      simp [h, hz]
    · have miss := (max_lt_iff_all k hk y t).mp (lt_of_not_ge h)
      have he : (∏ i, q (y i)) = ∏ i, Y.w (y i) := by
        exact Finset.prod_congr rfl (fun i _ => if_pos (miss i))
      simp [h, he]
  simp_rw [complement]
  rw [Finset.sum_sub_distrib, sum_iid_weights Y.w.support Y.w k, sum_iid_weights Y.w.support q k,
    Y.sum_one, one_pow, mass]

end CappedLaw


namespace CappedLaw
open LawLocalComp MeasureTheory

noncomputable def tail (Y : Law) (t : ℝ) := ∑ y ∈ Y.w.support with t ≤ y, Y.w y
noncomputable def cut (Y : Law) (k t : ℝ) := min 1 (k * tail Y t)

lemma tail_bounds (Y : Law) (t : ℝ) : 0 ≤ tail Y t ∧ tail Y t ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun i _ => Y.nonneg i
  · calc
      _ ≤ ∑ y ∈ Y.w.support, Y.w y :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => Y.nonneg i
      _ = 1 := Y.sum_one

lemma binomial (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    min 1 (k*p) / 2 ≤ 1-(1-p)^k ∧ 1-(1-p)^k ≤ min 1 (k*p) := by
  have h0 : 0 ≤ 1-p := sub_nonneg.mpr hp1
  have hpos := pow_nonneg h0 k
  have h1 : (1+k*p)*(1-p)^k ≤ 1 := by
    calc
      (1+k*p)*(1-p)^k ≤ (1+p)^k*(1-p)^k :=
        mul_le_mul_of_nonneg_right (one_add_mul_le_pow (by linarith) k) hpos
      _ ≤ 1 := by
        rw [← mul_pow]
        exact pow_le_one₀ (mul_nonneg (by positivity) h0) (by nlinarith [sq_nonneg p])
  constructor
  · rcases le_total (k*p) 1 with h | h
    · rw [min_eq_right h]
      by_contra! f
      nlinarith [mul_lt_mul_of_pos_left f (by positivity : 0 < 1+k*p),
        mul_nonneg (show 0 ≤ k*p by positivity) (sub_nonneg.mpr h)]
    · rw [min_eq_left h]
      nlinarith [mul_le_mul_of_nonneg_right h hpos]
  · refine le_min (by linarith) ?_
    have g := one_add_mul_le_pow (show -2 ≤ -p by linarith) k
    rw [← sub_eq_add_neg] at g
    linarith


noncomputable def atom (x t : ℝ) := if t ≤ x then (1:ℝ) else 0

lemma atom_ind (x : ℝ) :
    atom x = (Set.Iic x).indicator (fun _ => (1:ℝ)) := by
  funext t
  simp [Set.indicator,atom]

lemma atom_int (x : ℝ) : IntegrableOn (atom x) (Set.Ioi 0) := by
  rw [atom_ind, IntegrableOn, integrable_indicator_iff measurableSet_Iic]
  refine integrableOn_const ?_
  rw [Measure.restrict_apply measurableSet_Iic, Set.Iic_inter_Ioi, Real.volume_Ioc]
  exact ENNReal.ofReal_ne_top

lemma atom_integral (x : ℝ) (hx : 0 ≤ x) :
    ∫ t in Set.Ioi (0 : ℝ), atom x t = x := by
  rw [atom_ind,setIntegral_indicator measurableSet_Iic,Set.Ioi_inter_Iic,setIntegral_const]
  simp [Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal hx]

lemma tail_int (Y : Law) : IntegrableOn (tail Y) (Set.Ioi 0) := by
  have h (y : ℝ) (_ : y ∈ Y.w.support) :
      Integrable (fun t => Y.w y * atom y t) (volume.restrict (Set.Ioi (0:ℝ))) :=
    (atom_int y).integrable.const_mul _
  have e : tail Y = fun t => ∑ y ∈ Y.w.support, Y.w y * atom y t := by
    funext t
    simp [tail, Finset.sum_filter, atom,mul_ite]
  rw [e]
  exact integrable_finsetSum _ h

lemma cut_nonneg (Y : Law) (k : ℝ) (hk : 0 ≤ k) (t : ℝ) : 0 ≤ cut Y k t :=
  le_min zero_le_one (mul_nonneg hk (tail_bounds Y t).1)

lemma cut_int (Y : Law) (k : ℝ) (hk : 0 ≤ k) : IntegrableOn (cut Y k) (Set.Ioi 0) := by
  have g := (tail_int Y).integrable.const_mul k
  refine g.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
  · exact (aestronglyMeasurable_const (b:=(1:ℝ))).inf g.aestronglyMeasurable
  · rw [Real.norm_eq_abs,abs_of_nonneg (cut_nonneg Y k hk t)]
    exact min_le_right _ _

lemma cap_monotone (Y : Law) : MonotoneOn (capTail Y) (Set.Ici 0) := by
  intro x hx y hy hxy
  apply integral_mono (cut_int Y x hx).integrable (cut_int Y y hy).integrable
  exact fun t => min_le_min_left _ (mul_le_mul_of_nonneg_right hxy (tail_bounds Y t).1)

lemma cap_concave (Y : Law) : ConcaveOn ℝ (Set.Ici 0) (capTail Y) := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy a b ha hb hab
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  simp only [smul_eq_mul]
  have h1 := (cut_int Y x hx).integrable.const_mul a
  have h2 := (cut_int Y y hy).integrable.const_mul b
  have h3 := (cut_int Y (a*x + b*y) (by positivity)).integrable
  have hint : Integrable (fun t => a * cut Y x t + b * cut Y y t)
      (volume.restrict (Set.Ioi (0:ℝ))) := h1.add h2
  change a * (∫ t in Set.Ioi (0:ℝ), cut Y x t) + b * (∫ t in Set.Ioi (0:ℝ), cut Y y t) ≤ _
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add h1 h2]
  refine integral_mono hint h3 (fun t => ?_)
  unfold cut
  apply le_min
  · calc
      _ ≤ a*1 + b*1 := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)
      _ = 1 := by simpa using hab
  · calc
      _ ≤ a*(x*tail Y t) + b*(y*tail Y t) :=
        add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
      _ = _ := by simp only [tail]; ring
end CappedLaw

namespace CappedLaw
open LawLocalComp MeasureTheory

theorem sandwich (Y : Law) (k : ℕ) (hk : 1 ≤ k) :
    capTail Y k / 2 ≤ expMax Y k ∧ expMax Y k ≤ capTail Y k := by
  let S := Fintype.piFinset (fun _ : Fin k => Y.w.support)
  let W (y : Fin k → ℝ) := ∏ i, Y.w (y i)
  let V (y : Fin k → ℝ) := ⨆ i, y i
  let val (y : Fin k → ℝ) (t : ℝ) := W y * atom (V y) t
  have hn (y : Fin k → ℝ) (hy : y ∈ S) : 0 ≤ V y := by
    let i : Fin k := ⟨0,hk⟩
    have hyi := Fintype.mem_piFinset.mp hy i
    have h0 : 0 ≤ y i := Y.supp (y i) hyi
    exact h0.trans (le_ciSup (Set.finite_range y).bddAbove i)
  have hint (y : Fin k → ℝ) (_ : y ∈ S) :
      Integrable (val y) (volume.restrict (Set.Ioi 0)) :=
    (atom_int (V y)).integrable.const_mul (W y)
  have ei : expMax Y k = ∫ t in Set.Ioi (0:ℝ), ∑ y ∈ S, val y t := by
    rw [integral_finsetSum S hint]
    change (∑ y ∈ S, W y * V y) = _
    refine Finset.sum_congr rfl ?_
    intro y hy
    unfold val
    rw [integral_const_mul, atom_integral _ (hn y hy)]
  have capi := (cut_int Y k (Nat.cast_nonneg _)).integrable
  have step (t : ℝ) : cut Y k t / 2 ≤ ∑ y ∈ S, val y t ∧
                        (∑ y ∈ S, val y t) ≤ cut Y k t := by
    have e : (∑ y ∈ S, val y t) = 1 - (1 - tail Y t)^k := prob_max Y k hk t
    rw [e]
    exact binomial _ (tail_bounds Y t).1 (tail_bounds Y t).2 k
  rw [ei]
  constructor
  · change (∫ t in Set.Ioi (0:ℝ), cut Y k t) / 2 ≤ _
    rw [← integral_div]
    exact integral_mono (capi.div_const 2) (integrable_finsetSum S hint) (fun t => (step t).1)
  · exact integral_mono (integrable_finsetSum S hint) capi (fun t => (step t).2)

end CappedLaw

open LawLocalComp MeasureTheory

namespace CappedLaw

private noncomputable def affineMass (Y : Law) (t : ℝ) : ℝ :=
  ∑ y ∈ Y.w.support with t ≤ y, Y.w y

/-- At a positive threshold with positive tail mass, the least surviving atom
gives the same tail. This handles thresholds equal to an atom as well. -/
private theorem affineMass_atom (Y : Law) {t : ℝ} (ht : 0 < t)
    (hp : 0 < affineMass Y t) :
    ∃ z ∈ Y.w.support.filter (fun y => 0 < y), affineMass Y z = affineMass Y t := by
  let S := Y.w.support.filter (fun y => t ≤ y)
  have hs : S.Nonempty := by
    by_contra hn
    have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    change 0 < ∑ y ∈ S, Y.w y at hp
    simp [hempty] at hp
  let z := S.min' hs
  have hz : z ∈ S := S.min'_mem hs
  obtain ⟨hzm,htz⟩ := Finset.mem_filter.mp hz
  refine ⟨z, Finset.mem_filter.mpr ⟨hzm, ht.trans_le htz⟩, ?_⟩
  have he : Y.w.support.filter (fun y => z ≤ y) = S := by
    ext y
    constructor
    · intro hy
      obtain ⟨hym,hzy⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hym, htz.trans hzy⟩
    · intro hy
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, S.min'_le y hy⟩
  unfold affineMass
  rw [he]

private theorem affineMin {u v k p : ℝ} (hu : u ≤ k) (hv : k ≤ v) (hp : 0 ≤ p)
    (hgap : 0 < p → 1 / p ≤ u ∨ v ≤ 1 / p) :
    (v - u) * min 1 (k * p) =
      (v - k) * min 1 (u * p) + (k - u) * min 1 (v * p) := by
  have side : 1 ≤ u * p ∨ v * p ≤ 1 := by
    rcases hp.eq_or_lt with he | hpos
    · subst p
      simp
    · exact (hgap hpos).imp (div_le_iff₀ hpos).mp (le_div_iff₀ hpos).mp
  rcases side with h | h
  · have hk := h.trans (mul_le_mul_of_nonneg_right hu hp)
    have hv' := hk.trans (mul_le_mul_of_nonneg_right hv hp)
    rw [min_eq_left hk, min_eq_left h, min_eq_left hv']
    ring
  · have hk := (mul_le_mul_of_nonneg_right hv hp).trans h
    have hu' := (mul_le_mul_of_nonneg_right hu hp).trans hk
    rw [min_eq_right hk, min_eq_right hu', min_eq_right h]
    ring

theorem affine (Y : Law)
    (hint : ∀ k : ℝ, 0 ≤ k → IntegrableOn
      (fun t : ℝ => min 1 (k * ∑ y ∈ Y.w.support with t ≤ y, Y.w y)) (Set.Ioi (0 : ℝ))) :
    ∃ B : Finset ℝ, B.card ≤ (Y.w.support.filter (fun y => 0 < y)).card ∧
      ∀ u v : ℝ, 0 ≤ u → u < v → (∀ β ∈ B, β ≤ u ∨ v ≤ β) →
        ∃ α₀ α₁ : ℝ, ∀ k ∈ Set.Icc u v, capTail Y k = α₀ + α₁ * k := by
  let B := (Y.w.support.filter (fun y => 0 < y)).image (fun y => 1 / affineMass Y y)
  refine ⟨B, Finset.card_image_le, ?_⟩
  intro u v hu huv hgap
  refine ⟨(v * capTail Y u - u * capTail Y v) / (v - u),
    (capTail Y v - capTail Y u) / (v - u), ?_⟩
  intro k hk
  let f := fun (r t : ℝ) => min 1 (r * affineMass Y t)
  have hi (r : ℝ) (hr : 0 ≤ r) :
      Integrable (f r) (volume.restrict (Set.Ioi (0 : ℝ))) := hint r hr
  have hlin : (v - u) * capTail Y k =
      (v - k) * capTail Y u + (k - u) * capTail Y v := by
    change (v - u) * (∫ t in Set.Ioi (0 : ℝ), f k t) =
      (v - k) * (∫ t in Set.Ioi (0 : ℝ), f u t) +
        (k - u) * (∫ t in Set.Ioi (0 : ℝ), f v t)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hi u hu).const_mul (v - k)) ((hi v (hu.trans huv.le)).const_mul (k - u))]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have hp : 0 ≤ affineMass Y t :=
      Finset.sum_nonneg (fun y _ => Y.nonneg y)
    apply affineMin hk.1 hk.2 hp
    intro hpos
    obtain ⟨z,hz,he⟩ := affineMass_atom Y ht hpos
    apply hgap (1 / affineMass Y t)
    exact Finset.mem_image.mpr ⟨z,hz,congrArg (fun p : ℝ => 1 / p) he⟩
  have hne : v - u ≠ 0 := (sub_pos.mpr huv).ne'
  field_simp [hne]
  linarith only [hlin]

end CappedLaw

open LawLocalComp MeasureTheory CappedLaw

theorem solution (Y : Law) :
    (∀ k : ℕ, 1 ≤ k → capTail Y k / 2 ≤ expMax Y k ∧ expMax Y k ≤ capTail Y k) ∧
    (∀ k : ℝ, 0 ≤ k → 0 ≤ capTail Y k) ∧ MonotoneOn (capTail Y) (Set.Ici 0) ∧
    ConcaveOn ℝ (Set.Ici 0) (capTail Y) ∧
    ∃ B : Finset ℝ, B.card ≤ (Y.w.support.filter (fun y => 0 < y)).card ∧
      ∀ u v : ℝ, 0 ≤ u → u < v → (∀ β ∈ B, β ≤ u ∨ v ≤ β) →
        ∃ α₀ α₁ : ℝ, ∀ k ∈ Set.Icc u v, capTail Y k = α₀ + α₁ * k := by
  refine ⟨sandwich Y, ?_, cap_monotone Y, cap_concave Y, affine Y (cut_int Y)⟩
  exact fun k hk => integral_nonneg (cut_nonneg Y k hk)

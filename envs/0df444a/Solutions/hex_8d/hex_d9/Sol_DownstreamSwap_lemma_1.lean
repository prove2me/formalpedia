-- Prove2me | solution 1 for DownstreamSwap.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:09:48.833323+00:00
-- url     : https://prove2.me/submissions/6d08c925-3339-4e62-b119-7e8ea81fe7cf

import Definitions.hex_51.hex_6e.Def_DownstreamSwap_Model
open DownstreamSwap Finset

private lemma aggregate {d : ℕ} {I : Type*} (s : Finset I)
    {C : Set (Fin d → ℝ)} (hc : Convex ℝ C) {f : (Fin d → ℝ) → ℝ}
    (hf : IsAffineOn C f) {L : ℝ}
    (hl : ∀ x ∈ C, ∀ y ∈ C, |f x - f y| ≤ L * ‖x-y‖)
    (x y : I → Fin d → ℝ) (hx : ∀ i, x i ∈ C) (hy : ∀ i, y i ∈ C) :
    |(∑ i ∈ s, f (x i)) - ∑ i ∈ s, f (y i)| ≤ L * ‖∑ i ∈ s, (x i - y i)‖ := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hp : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have hpos : 0 < ∑ _i ∈ s, (1 : ℝ) := by simpa using hp
  have hcombo : ∀ x ∈ C, ∀ y ∈ C, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
      f (a • x + b • y) = a • f x + b • f y := by
    intro x hx y hy a b ha hb hab
    convert hf x hx y hy a ha (by linarith) using 1 <;> simp [show 1-a=b by linarith, smul_eq_mul]
  have cv : ConvexOn ℝ C f := ⟨hc, fun x hx y hy a b ha hb hab => (hcombo x hx y hy a b ha hb hab).le⟩
  have cc : ConcaveOn ℝ C f := ⟨hc, fun x hx y hy a b ha hb hab => (hcombo x hx y hy a b ha hb hab).ge⟩
  have mean (z : I → Fin d → ℝ) (hz : ∀ i, z i ∈ C) :=
    le_antisymm (cv.map_centerMass_le (fun _ _ => zero_le_one) hpos (fun i _ => hz i))
      (cc.le_map_centerMass (fun _ _ => zero_le_one) hpos (fun i _ => hz i))
  have bound := hl _ (hc.centerMass_mem (fun _ _ => zero_le_one) hpos (fun i _ => hx i))
    _ (hc.centerMass_mem (fun _ _ => zero_le_one) hpos (fun i _ => hy i))
  rw [mean x hx, mean y hy] at bound
  simp only [Finset.centerMass, sum_const, nsmul_eq_mul, mul_one, one_smul,
    Function.comp_apply, smul_eq_mul] at bound
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hp), ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)] at bound
  rw [sum_sub_distrib]
  apply (mul_le_mul_iff_right₀ (inv_pos.mpr hp)).mp
  simpa only [one_mul, mul_left_comm] using bound

theorem solution {d T : ℕ} {A : Type*} [Fintype A] [LinearOrder A] [Nonempty A]
    (C : Set (Fin d → ℝ)) (hconv : Convex ℝ C) (hcomp : IsCompact C)
    (u : A → (Fin d → ℝ) → ℝ) (hu : IsUtility C u) (L : ℝ)
    (hL : ∀ a, ∀ x ∈ C, ∀ y ∈ C, |u a x - u a y| ≤ L * ‖x - y‖)
    (π : Fin T → (Fin d → ℝ) × (Fin d → ℝ)) (hπ : ∀ t, (π t).1 ∈ C ∧ (π t).2 ∈ C) :
    dsr π u ≤ 2 * L * ∑ a, bias π (brRegion C u a) := by
  classical
  apply ciSup_le
  intro φ
  let r (t : Fin T) := br u (π t).1
  change (∑ t, (u (φ (r t)) (π t).2 - u (r t) (π t).2)) ≤ _
  rw [← Finset.univ.sum_fiberwise r, Finset.mul_sum]
  apply sum_le_sum
  intro a _
  let s := univ.filter (fun t => r t = a)
  have ha (t) (ht : t ∈ s) : r t = a := (mem_filter.mp ht).2
  have hbest (t) (ht : t ∈ s) : u (φ a) (π t).1 ≤ u a (π t).1 := by
    have h : r t ∈ Finset.univ.filter (fun b => ∀ c, u c (π t).1 ≤ u b (π t).1) :=
      Finset.min'_mem _ _
    simpa only [ha t ht] using (mem_filter.mp h).2 (φ a)
  have hb : bias π (brRegion C u a) = ‖∑ t ∈ s, ((π t).1 - (π t).2)‖ := by
    simp only [bias, s, sum_filter, brRegion, Set.mem_setOf_eq, (hπ _).1, true_and, r]
  have agg (b : A) := aggregate s hconv (hu b).1 (hL b) (fun t => (π t).1)
    (fun t => (π t).2) (fun t => (hπ t).1) (fun t => (hπ t).2)
  have he : (∑ t ∈ s, (u (φ (r t)) (π t).2 - u (r t) (π t).2)) =
      ∑ t ∈ s, (u (φ a) (π t).2 - u a (π t).2) :=
    sum_congr rfl fun t ht => by rw [ha t ht]
  change (∑ t ∈ s, _) ≤ _
  rw [he, sum_sub_distrib, hb]
  linarith [sum_le_sum hbest, (abs_le.mp (agg a)).2, (abs_le.mp (agg (φ a))).1]

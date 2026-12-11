-- Prove2me | solution 1 for DaviesMFHeis.lemma_D_6_corrected
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T00:21:11.938892+00:00
-- url     : https://prove2.me/submissions/455af1ec-8fe1-4134-9f8e-af44b6de5e16

/- Adapted from the Apache-2.0 Formal Papers interval-mesh proofs. -/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Set MeasureTheory
namespace DaviesQuadrature

private theorem cell_subset {k : ℕ} (x : Fin (k + 1) → ℝ) (hx : Monotone x) (i : Fin k) :
    Icc (x i.castSucc) (x i.succ) ⊆ Icc (x 0) (x (Fin.last k)) :=
  Icc_subset_Icc (hx (Fin.zero_le _)) (hx (Fin.le_last _))

private theorem sum_cells {k : ℕ} (x : Fin (k + 1) → ℝ) (hx : Monotone x) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (x 0) (x (Fin.last k)))) :
    ∫ t in x 0..x (Fin.last k), f t = ∑ i : Fin k, ∫ t in x i.castSucc..x i.succ, f t := by
  induction k with
  | zero => simp
  | succ k ih =>
    let y (i : Fin (k + 1)) := x i.castSucc
    have hy : Monotone y := hx.comp (fun _ _ h => h)
    have hxy := hx (Fin.le_last (Fin.last k).castSucc)
    have hf' : ContinuousOn f (Icc (y 0) (y (Fin.last k))) :=
      hf.mono (Icc_subset_Icc (by rfl) hxy)
    rw [Fin.sum_univ_castSucc]
    have heq : (∑ i : Fin k, ∫ t in x i.castSucc.castSucc..x i.castSucc.succ, f t) =
        ∑ i : Fin k, ∫ t in y i.castSucc..y i.succ, f t :=
      Finset.sum_congr rfl fun i _ => by simp [y, Fin.castSucc_succ]
    rw [heq, ← ih y hy hf', Fin.succ_last]
    apply (intervalIntegral.integral_add_adjacent_intervals _ _).symm
    · exact hf'.intervalIntegrable_of_Icc (hy (Fin.zero_le _))
    · exact (hf.mono (Icc_subset_Icc (hx (Fin.zero_le _)) le_rfl)).intervalIntegrable_of_Icc hxy

private theorem cover {d : ℕ} (t : Fin (d + 2) → ℝ) {y : ℝ} (h0 : t 0 ≤ y)
    (h1 : y ≤ t (Fin.last (d + 1))) : ∃ i : Fin (d+1), y ∈ Icc (t i.castSucc) (t i.succ) := by
  induction d with
  | zero => exact ⟨0, h0, h1⟩
  | succ d ih =>
    by_cases h : y ≤ t (Fin.last (d+1)).castSucc
    · obtain ⟨i, hi⟩ := ih (fun j => t j.castSucc) h0 h
      exact ⟨i.castSucc, hi.1, by simpa [Fin.castSucc_succ] using hi.2⟩
    · exact ⟨Fin.last (d+1), le_of_not_ge h, by simpa using h1⟩

theorem separated_sum_le_integral_of_monotoneOn_or_antitoneOn {a b δ M : ℝ}
    (s : Finset ℝ) (f : ℝ → ℝ) (hab : a ≤ b) (hδ : 0 < δ)
    (hs : (s : Set ℝ) ⊆ Icc a b) (hgap : ∀ x ∈ s, ∀ y ∈ s, x < y → δ ≤ y - x)
    (hf : ContinuousOn f (Icc a b)) (hf₀ : ∀ x ∈ Icc a b, 0 ≤ f x)
    (hfM : ∀ x ∈ Icc a b, f x ≤ M)
    (hm : MonotoneOn f (Icc a b) ∨ AntitoneOn f (Icc a b)) :
    δ * ∑ x ∈ s, f x ≤ (∫ x in a..b, f x) + δ * M := by
  classical
  have hint := hf.intervalIntegrable_of_Icc hab (μ := volume)
  have hM := (hf₀ a ⟨le_rfl, hab⟩).trans (hfM a ⟨le_rfl, hab⟩)
  cases hcard : s.card with
  | zero =>
    have hemp := Finset.card_eq_zero.mp hcard
    simp only [hemp, Finset.sum_empty, mul_zero]
    exact add_nonneg (intervalIntegral.integral_nonneg hab hf₀) (mul_nonneg hδ.le hM)
  | succ k =>
    let x := s.orderEmbOfFin hcard
    have hx (i) : x i ∈ s := s.orderEmbOfFin_mem hcard i
    have hsub : Icc (x 0) (x (Fin.last k)) ⊆ Icc a b :=
      Icc_subset_Icc (hs (hx _)).1 (hs (hx _)).2
    have hiQ := (hf.mono hsub).intervalIntegrable_of_Icc (x.monotone (Fin.zero_le _)) (μ := volume)
    have hquad : (∑ i : Fin k, ∫ t in x i.castSucc..x i.succ, f t) ≤ ∫ t in a..b, f t := by
      rw [← sum_cells x x.monotone (hf.mono hsub)]
      apply intervalIntegral.integral_mono_interval (hs (hx _)).1 (x.monotone (Fin.zero_le _))
        (hs (hx _)).2 _ hint
      exact (ae_restrict_iff' measurableSet_Ioc).2
        (Filter.Eventually.of_forall fun t ht => hf₀ t (Ioc_subset_Icc_self ht))
    have hcell (i : Fin k) (u : ℝ) (hu : 0 ≤ u)
        (hlower : ∀ t ∈ Icc (x i.castSucc) (x i.succ), u ≤ f t) :
        δ * u ≤ ∫ t in x i.castSucc..x i.succ, f t := by
      have hsep := hgap _ (hx i.castSucc) _ (hx i.succ) (x.strictMono (Fin.castSucc_lt_succ))
      have hinc := (hf.mono ((cell_subset x x.monotone i).trans hsub)).intervalIntegrable_of_Icc
        (x.monotone (Fin.castSucc_lt_succ.le)) (μ := volume)
      calc
        δ * u ≤ (x i.succ - x i.castSucc) * u := mul_le_mul_of_nonneg_right hsep hu
        _ = ∫ _ in x i.castSucc..x i.succ, u := by simp [intervalIntegral.integral_const]
        _ ≤ _ := intervalIntegral.integral_mono_on (x.monotone (Fin.castSucc_lt_succ.le))
          (intervalIntegrable_const) hinc hlower
    have hsum : ∑ i : Fin (k + 1), f (x i) = ∑ t ∈ s, f t := by
      calc
        _ = ∑ z : s, f z := (s.orderIsoOfFin hcard).toEquiv.sum_comp (fun z : s => f z)
        _ = _ := Finset.sum_attach _ _
    rw [← hsum]
    rcases hm with h | h
    · have hleft (i : Fin k) := hcell i (f (x i.castSucc)) (hf₀ _ (hs (hx _)))
        (fun t ht => h (hs (hx _)) (hsub (cell_subset x x.monotone i ht)) ht.1)
      rw [Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
      exact add_le_add ((Finset.sum_le_sum fun i _ => hleft i).trans hquad)
        (mul_le_mul_of_nonneg_left (hfM _ (hs (hx _))) hδ.le)
    · have hright (i : Fin k) := hcell i (f (x i.succ)) (hf₀ _ (hs (hx _)))
        (fun t ht => h (hsub (cell_subset x x.monotone i ht)) (hs (hx _)) ht.2)
      rw [Fin.sum_univ_succ, mul_add, Finset.mul_sum, add_comm]
      exact add_le_add ((Finset.sum_le_sum fun i _ => hright i).trans hquad)
        (mul_le_mul_of_nonneg_left (hfM _ (hs (hx _))) hδ.le)


end DaviesQuadrature

open DaviesQuadrature

theorem solution (h : ℝ → ℝ) (h0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ h x)
    (hC : ContDiffOn ℝ 1 h (Icc 0 1)) (d : ℕ) (t : Fin (d + 2) → ℝ) (ht0 : t 0 = 0)
    (ht1 : t (Fin.last (d + 1)) = 1) (htm : Monotone t)
    (hmono : ∀ k : Fin (d + 1), MonotoneOn h (Icc (t k.castSucc) (t k.succ)) ∨
      AntitoneOn h (Icc (t k.castSucc) (t k.succ)))
    (N : ℕ) (x : Fin N → ℝ) (hx : StrictMono x) (hx01 : ∀ i, x i ∈ Icc (0 : ℝ) 1)
    (Δ : ℝ) (hΔ : 0 < Δ) (hΔx : ∀ i j, i ≠ j → Δ ≤ |x i - x j|) (j l : Fin N) (hjl : j ≤ l) :
    ∑ i ∈ Finset.Icc j l, h (x i) ≤
      Δ⁻¹ * (∫ y in x j..x l, h y) + (d + 1) * sSup (h '' Icc (x j) (x l)) := by
  classical
  let a := x j
  let b := x l
  let clip (z : ℝ) := max a (min b z)
  let u (i : Fin (d+2)) := clip (t i)
  have hab : a ≤ b := hx.monotone hjl
  have ua (i) : a ≤ u i := le_max_left ..
  have ub (i) : u i ≤ b := max_le hab (min_le_left ..)
  have um : Monotone u := fun i k hik => max_le_max le_rfl (min_le_min le_rfl (htm hik))
  have u0 : u 0 = a := by
    change max a (min b (t 0)) = a
    rw [ht0, min_eq_right (show 0 ≤ b from (hx01 l).1), max_eq_left (show 0 ≤ a from (hx01 j).1)]
  have u1 : u (Fin.last (d+1)) = b := by
    change max a (min b _) = b
    rw [ht1, min_eq_left (show b ≤ 1 from (hx01 l).2), max_eq_right hab]
  let I := Icc a b
  have hi : I ⊆ Icc 0 1 := Icc_subset_Icc (hx01 j).1 (hx01 l).2
  have hc := hC.continuousOn.mono hi
  let S := (Finset.Icc j l).image x
  have hS : ∀ z ∈ S, z ∈ I := by
    rintro _ hz
    obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hz
    exact ⟨hx.monotone (Finset.mem_Icc.mp hi').1, hx.monotone (Finset.mem_Icc.mp hi').2⟩
  have sep : ∀ z ∈ S, ∀ w ∈ S, z < w → Δ ≤ w-z := by
    intro z hz w hw hzw
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hw
    simpa [abs_of_neg (sub_neg.mpr hzw)] using hΔx i k (hx.lt_iff_lt.mp hzw).ne
  let M := sSup (h '' I)
  let cell (i : Fin (d+1)) := Icc (u i.castSucc) (u i.succ)
  let samples (i : Fin (d+1)) := S.filter fun z => z ∈ cell i
  have sub (i) : cell i ⊆ I := Icc_subset_Icc (ua _) (ub _)
  have piece (i : Fin (d+1)) : Δ * ∑ z ∈ samples i, h z ≤
      (∫ y in u i.castSucc..u i.succ, h y) + Δ * M := by
    apply separated_sum_le_integral_of_monotoneOn_or_antitoneOn _ _ (um Fin.castSucc_lt_succ.le) hΔ
      (fun z hz => (Finset.mem_filter.mp hz).2)
      (fun z hz w hw => sep z (Finset.mem_filter.mp hz).1 w (Finset.mem_filter.mp hw).1)
      (hc.mono (sub i)) (fun z hz => h0 z (hi (sub i hz)))
      (fun z hz => le_csSup (isCompact_Icc.bddAbove_image hc) ⟨z, sub i hz, rfl⟩)
    rcases (um (Fin.castSucc_lt_succ (i := i)).le).eq_or_lt with he|hlt
    · rw [he]
      exact Or.inl (by simp)
    · have hlow : t i.castSucc ≤ u i.castSucc := by
        have H := hlt.trans_le (ub _)
        dsimp [u,clip] at H ⊢
        exact le_max_of_le_right ((min_eq_right (by grind : t i.castSucc ≤ b)).ge)
      have hhigh : u i.succ ≤ t i.succ := by
        have H := (ua _).trans_lt hlt
        dsimp [u,clip] at H ⊢
        exact max_le (by grind) (min_le_right ..)
      exact (hmono i).imp (fun hm => hm.mono (Icc_subset_Icc hlow hhigh))
        (fun hm => hm.mono (Icc_subset_Icc hlow hhigh))
  have hcover : ∑ z ∈ S, h z ≤ ∑ i, ∑ z ∈ samples i, h z := by
    simp only [samples, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro z hz
    obtain ⟨i, hzi⟩ := cover u (u0 ▸ (hS z hz).1) (u1 ▸ (hS z hz).2)
    have H := Finset.single_le_sum (s := Finset.univ) (a := i)
      (f := fun k => if z ∈ cell k then h z else 0)
      (fun k _ => by split_ifs <;> first | exact h0 z (hi (hS z hz)) | exact le_rfl) (Finset.mem_univ _)
    simpa only [if_pos (show z ∈ cell i from hzi)] using H
  have hint := sum_cells u um (show ContinuousOn h _ by simpa [u0,u1] using hc)
  rw [u0,u1] at hint
  have H := (mul_le_mul_of_nonneg_left hcover hΔ.le).trans
    (by simpa only [← Finset.mul_sum] using Finset.sum_le_sum fun i _ => piece i)
  rw [Finset.sum_add_distrib, ← hint] at H
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at H
  dsimp only [S] at H
  rw [Finset.sum_image (fun _ _ _ _ he => hx.injective he)] at H
  change _ ≤ Δ⁻¹ * (∫ y in a..b, h y) + (d+1 : ℝ) * M
  rw [← div_eq_inv_mul, ← sub_le_iff_le_add, le_div_iff₀ hΔ]
  linarith [H]

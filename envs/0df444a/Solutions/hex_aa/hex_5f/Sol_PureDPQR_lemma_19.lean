-- Prove2me | solution 1 for PureDPQR.lemma_19
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T03:49:12.403736+00:00
-- url     : https://prove2.me/submissions/91d64766-0b0a-4007-b9db-30548d6d3647

import Mathlib
import Definitions.hex_a3.hex_67.Def_PureDPQR_IsDP
import Definitions.hex_a5.hex_58.Def_PureDPQR_transcriptProb

open PureDPQR

namespace PureDPQRAux

theorem log_one_sub_ge (z : ℝ) (h : |z| ≤ 1 / 2) : -z - z ^ 2 ≤ Real.log (1 - z) := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  rcases le_or_gt 0 z with hz | hz
  · have hs := Real.abs_log_sub_add_sum_range_le (x := z) (by rw [abs_of_nonneg hz]; linarith) 4
    rw [abs_of_nonneg hz] at hs
    have hs' := (abs_le.mp hs).1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hs'
    norm_num at hs'
    have hb : z ^ 5 / (1 - z) ≤ 2 * z ^ 5 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [pow_nonneg hz 5]
    have h3 : z ^ 3 ≤ z ^ 2 / 2 := by
      have := mul_nonneg (sq_nonneg z) (sub_nonneg.mpr h2)
      nlinarith [this]
    have h4 : z ^ 4 ≤ z ^ 2 / 4 := by
      have := mul_le_mul_of_nonneg_left h3 hz
      nlinarith [this, h3]
    have h5 : z ^ 5 ≤ z ^ 2 / 8 := by
      have := mul_le_mul_of_nonneg_left h4 hz
      nlinarith [this, h3]
    linarith [sq_nonneg z]
  · have hu := Real.one_sub_inv_le_log_of_pos (x := 1 - z) (by linarith)
    have hne : (1 - z) ≠ 0 := by linarith
    have h3 : -z - z ^ 2 ≤ 1 - (1 - z)⁻¹ := by
      rw [← sub_nonneg]
      have e : 1 - (1 - z)⁻¹ - (-z - z ^ 2) = (-z) ^ 3 / (1 - z) := by
        field_simp
        ring
      rw [e]
      exact div_nonneg (pow_nonneg (by linarith) 3) (by linarith)
    linarith

theorem step {K d : ℕ} (ρ : ℝ) (s : Fin K → Fin d → ℝ) (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 2)
    (hs : ∀ a j, |s a j| ≤ 1) (hd : 0 < d) (p q : Fin d → ℝ) (hp : ∀ j, 0 < p j)
    (hp1 : ∑ j, p j = 1) (hq : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1) (a : Fin K) :
    (∀ j, 0 < mwStep ρ s p a j) ∧ ∑ j, mwStep ρ s p a j = 1 ∧
      ρ * dot (p - q) (s a) ≤
        ∑ j, q j * Real.log (mwStep ρ s p a j) - ∑ j, q j * Real.log (p j) + ρ ^ 2 := by
  have hz : ∀ j, |ρ * s a j| ≤ 1 / 2 := by
    intro j
    rw [abs_mul, abs_of_pos hρ]
    calc ρ * |s a j| ≤ ρ * 1 := mul_le_mul_of_nonneg_left (hs a j) hρ.le
      _ ≤ 1 / 2 := by linarith
  have hfac : ∀ j, 0 < 1 - ρ * s a j := fun j => by
    have := (abs_le.mp (hz j)).2
    linarith
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∑ b, p b * (1 - ρ * s a b) := ⟨_, rfl⟩
  have hZpos : 0 < Z := by
    rw [hZ]
    exact Finset.sum_pos (fun b _ => mul_pos (hp b) (hfac b)) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hZ1 : Z - 1 = -ρ * ∑ b, p b * s a b := by
    have h0 : ∑ b, p b * (1 - ρ * s a b) = ∑ b, p b - ρ * ∑ b, p b * s a b := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro b _
      ring
    rw [hZ, h0, hp1]
    ring
  have hmw : ∀ j, mwStep ρ s p a j = p j * (1 - ρ * s a j) / Z := by
    intro j
    rw [hZ]
    rfl
  have hpos : ∀ j, 0 < mwStep ρ s p a j := fun j => by
    rw [hmw]
    exact div_pos (mul_pos (hp j) (hfac j)) hZpos
  refine ⟨hpos, ?_, ?_⟩
  · simp_rw [hmw]
    rw [← Finset.sum_div, ← hZ, div_self hZpos.ne']
  · have hlog : ∀ j, Real.log (mwStep ρ s p a j) =
        Real.log (p j) + Real.log (1 - ρ * s a j) - Real.log Z := by
      intro j
      rw [hmw, Real.log_div (mul_pos (hp j) (hfac j)).ne' hZpos.ne',
        Real.log_mul (hp j).ne' (hfac j).ne']
    have hsum : ∑ j, q j * Real.log (mwStep ρ s p a j) - ∑ j, q j * Real.log (p j) =
        ∑ j, q j * Real.log (1 - ρ * s a j) - Real.log Z := by
      rw [← Finset.sum_sub_distrib]
      have h0 : ∀ j, q j * Real.log (mwStep ρ s p a j) - q j * Real.log (p j) =
          q j * Real.log (1 - ρ * s a j) - q j * Real.log Z := by
        intro j
        rw [hlog]
        ring
      rw [Finset.sum_congr rfl (fun j _ => h0 j), Finset.sum_sub_distrib, ← Finset.sum_mul, hq1,
        one_mul]
    rw [hsum]
    have hlogZ : Real.log Z ≤ Z - 1 := Real.log_le_sub_one_of_pos hZpos
    have hterm : ∀ j, q j * (-(ρ * s a j) - ρ ^ 2) ≤ q j * Real.log (1 - ρ * s a j) := by
      intro j
      apply mul_le_mul_of_nonneg_left _ (hq j)
      have h1 := log_one_sub_ge (ρ * s a j) (hz j)
      have h2 : (ρ * s a j) ^ 2 ≤ ρ ^ 2 := by
        rw [mul_pow]
        have h3 : s a j ^ 2 ≤ 1 := by
          have h4 := abs_le.mp (hs a j)
          nlinarith
        nlinarith [sq_nonneg ρ]
      linarith
    have hS := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hterm j)
    have hSe : ∑ j, q j * (-(ρ * s a j) - ρ ^ 2) = -ρ * ∑ j, q j * s a j - ρ ^ 2 := by
      have h0 : ∀ j, q j * (-(ρ * s a j) - ρ ^ 2) = -ρ * (q j * s a j) - q j * ρ ^ 2 := by
        intro j
        ring
      rw [Finset.sum_congr rfl (fun j _ => h0 j), Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, hq1, one_mul]
    have hdot : dot (p - q) (s a) = ∑ b, p b * s a b - ∑ j, q j * s a j := by
      unfold dot
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [Pi.sub_apply]
      ring
    rw [hdot]
    rw [hSe] at hS
    rw [hZ1] at hlogZ
    linarith

end PureDPQRAux

theorem solution {K d T : ℕ} (N : ℕ) (ρ : ℝ) (s : Fin K → Fin d → ℝ) (hN : 1 ≤ N)
    (hT : 1 ≤ T) (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 2) (hs : ∀ a j, |s a j| ≤ 1)
    (y : Fin T → Fin K) (h : Fin d → ℕ) (hh : h ∈ histograms N d) :
    ∑ t : Fin T, dot ((N : ℝ) • iterate ρ s y t - fun j => (h j : ℝ)) (s (y t)) ≤
      (N : ℝ) * (Real.log d / ρ + ρ * T) := by
  have hh' : ∑ j, h j = N := hh
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0
      simp at hh'
      omega
    · exact h0
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨q, hq⟩ : ∃ q : Fin d → ℝ, ∀ j, q j = (h j : ℝ) / N := ⟨_, fun _ => rfl⟩
  have hq0 : ∀ j, 0 ≤ q j := fun j => by rw [hq]; positivity
  have hq1 : ∑ j, q j = 1 := by
    simp_rw [hq]
    rw [← Finset.sum_div]
    have h0 : (∑ j, (h j : ℝ)) = N := by exact_mod_cast hh'
    rw [h0, div_self hNr.ne']
  obtain ⟨y', hy'⟩ : ∃ y' : ℕ → Fin K, ∀ u (hu : u < T), y' u = y ⟨u, hu⟩ :=
    ⟨fun u => if hu : u < T then y ⟨u, hu⟩ else y ⟨0, hT⟩, fun u hu => dif_pos hu⟩
  have hstepH : ∀ u, u < T →
      iterate ρ s y (u + 1) = mwStep ρ s (iterate ρ s y u) (y' u) := by
    intro u hu
    rw [iterate, dif_pos hu, hy' u hu]
  have hH0 : iterate ρ s y 0 = fun _ => 1 / (d : ℝ) := by rw [iterate]
  have main : ∀ t, t ≤ T → (∀ j, 0 < iterate ρ s y t j) ∧ ∑ j, iterate ρ s y t j = 1 ∧
      ρ * ∑ u ∈ Finset.range t, dot (iterate ρ s y u - q) (s (y' u)) ≤
        ∑ j, q j * Real.log (iterate ρ s y t j) -
          ∑ j, q j * Real.log (iterate ρ s y 0 j) + ρ ^ 2 * t := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨fun j => by rw [hH0]; exact one_div_pos.mpr hdr, ?_, by
        simp only [Finset.range_zero, Finset.sum_empty, mul_zero, sub_self, Nat.cast_zero,
          zero_add, le_refl]⟩
      rw [hH0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div,
        div_self hdr.ne']
    | succ t ih =>
      intro ht
      obtain ⟨hp, hp1, hih⟩ := ih (by omega)
      obtain ⟨h1, h2, h3⟩ := PureDPQRAux.step ρ s hρ hρ' hs hd (iterate ρ s y t) q hp hp1 hq0 hq1
        (y' t)
      rw [hstepH t (by omega)]
      refine ⟨h1, h2, ?_⟩
      rw [Finset.sum_range_succ, mul_add]
      push_cast
      linarith
  obtain ⟨hp, hp1, hfin⟩ := main T le_rfl
  have hle1 : ∑ j, q j * Real.log (iterate ρ s y T j) ≤ 0 := by
    apply Finset.sum_nonpos
    intro j _
    apply mul_nonpos_of_nonneg_of_nonpos (hq0 j)
    apply Real.log_nonpos (hp j).le
    rw [← hp1]
    exact Finset.single_le_sum (f := fun j => iterate ρ s y T j) (fun i _ => (hp i).le)
      (Finset.mem_univ j)
  have hlog0 : ∑ j, q j * Real.log (iterate ρ s y 0 j) = -Real.log d := by
    rw [hH0]
    simp only [one_div, Real.log_inv]
    rw [← Finset.sum_mul, hq1, one_mul]
  have hsumeq : ∑ t : Fin T, dot ((N : ℝ) • iterate ρ s y t - fun j => (h j : ℝ)) (s (y t)) =
      N * ∑ u ∈ Finset.range T, dot (iterate ρ s y u - q) (s (y' u)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun u => dot (iterate ρ s y u - q) (s (y' u))) T,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    have hyt : y' t = y t := by rw [hy' t t.isLt]
    rw [hyt]
    unfold dot
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hq]
    first
      | (field_simp; ring)
      | field_simp
  rw [hsumeq]
  have hSig : ρ * ∑ u ∈ Finset.range T, dot (iterate ρ s y u - q) (s (y' u)) ≤
      Real.log d + ρ ^ 2 * T := by
    rw [hlog0] at hfin
    linarith
  apply mul_le_mul_of_nonneg_left _ hNr.le
  have e : ρ * (Real.log d / ρ + ρ * T) = Real.log d + ρ ^ 2 * T := by
    field_simp
  exact le_of_mul_le_mul_left (by rw [e]; exact hSig) hρ

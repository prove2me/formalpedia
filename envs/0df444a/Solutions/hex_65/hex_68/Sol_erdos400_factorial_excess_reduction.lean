-- Prove2me | solution 1 for erdos400_factorial_excess_reduction
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-19T04:54:03.326279+00:00
-- url     : https://prove2.me/submissions/4ba60619-4113-40f1-ad29-4eace33b8f6c

import Mathlib

open Nat Finset Filter
open scoped Asymptotics Topology

theorem solution
    (hlow : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ x : ℕ in atTop,
      c₀ * x * Real.log x ≤ ∑ n ∈ Icc 1 x,
        ((sSup { ((∑ i, a i) - n) | (a : Fin 2 → ℕ) (_ : (∏ i, (a i) !) ∣ n !) } : ℕ) : ℝ))
    (hsq : ∀ k : ℕ, 2 ≤ k → ∃ L : ℝ,
      Tendsto (fun m : ℕ => (∑ n ∈ Icc 1 (m ^ 2),
        ((sSup { ((∑ i, a i) - n) | (a : Fin k → ℕ) (_ : (∏ i, (a i) !) ∣ n !) } : ℕ) : ℝ)) /
        (((m ^ 2 : ℕ) : ℝ) * Real.log ((m ^ 2 : ℕ) : ℝ))) atTop (𝓝 L)) :
    ∀ᵉ (k ≥ 2), ∃ c : ℝ,
      (fun x : ℕ ↦ (∑ n ∈ Icc 1 x,
        ((sSup { ((∑ i, a i) - n) | (a : Fin k → ℕ) (_ : (∏ i, (a i) !) ∣ n !) } : ℕ) : ℝ))) ~[atTop]
      (fun x : ℕ ↦ c * x * Real.log x) := by
  let g : ℕ → ℕ → ℕ := fun k n =>
    sSup { ((∑ i, a i) - n) | (a : Fin k → ℕ) (_ : (∏ i, (a i) !) ∣ n !) }
  have bdd : ∀ k n : ℕ,
      BddAbove { ((∑ i, a i) - n) | (a : Fin k → ℕ) (_ : (∏ i, (a i) !) ∣ n !) } := by
    intro k n
    refine ⟨k * n !, ?_⟩
    rintro x ⟨b, hb, rfl⟩
    calc (∑ i, b i) - n ≤ ∑ i, b i := Nat.sub_le _ _
      _ ≤ ∑ i : Fin k, (b i)! := Finset.sum_le_sum fun i _ => Nat.self_le_factorial _
      _ ≤ Finset.univ.card • n ! := by
          apply Finset.sum_le_card_nsmul; intro i _
          exact le_trans (Finset.single_le_prod' (fun j _ =>
            Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
            (Finset.mem_univ i)) (Nat.le_of_dvd (Nat.factorial_pos n) hb)
      _ = k * n ! := by simp [smul_eq_mul]
  have g_two_le : ∀ k n : ℕ, 2 ≤ k → g 2 n ≤ g k n := by
    intro k n hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    apply csSup_le'
    rintro x ⟨a, ha, rfl⟩
    set b : Fin (k' + 2) → ℕ := fun i =>
      if (i : ℕ) = 0 then a 0 else if (i : ℕ) = 1 then a 1 else 0 with hb
    have hprod : ∏ i, (b i)! = ∏ i, (a i)! := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_two]
      simp [hb]
    have hsum : ∑ i, b i = ∑ i, a i := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_two]
      simp [hb]
    rw [← hsum]
    exact le_csSup (bdd _ n) ⟨b, hprod ▸ ha, rfl⟩
  have F_pos : ∀ {x : ℕ}, 2 ≤ x → 0 < (x : ℝ) * Real.log x := by
    intro x hx
    have : (2 : ℝ) ≤ x := by exact_mod_cast hx
    exact mul_pos (by linarith) (Real.log_pos (by linarith))
  have F_mono : ∀ {x y : ℕ}, 1 ≤ x → x ≤ y →
      (x : ℝ) * Real.log x ≤ (y : ℝ) * Real.log y := by
    intro x y hx h
    have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
    have hxy : (x : ℝ) ≤ y := by exact_mod_cast h
    exact mul_le_mul hxy (Real.log_le_log (by linarith) hxy) (Real.log_nonneg hx') (by linarith)
  have tendsto_sqrt : Tendsto Nat.sqrt atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b * b, fun _ hx => Nat.le_sqrt.2 hx⟩
  have ratio_tendsto :
      Tendsto (fun m : ℕ => ((((m + 1) ^ 2 : ℕ) : ℝ) * Real.log (((m + 1) ^ 2 : ℕ) : ℝ)) /
        (((m ^ 2 : ℕ) : ℝ) * Real.log ((m ^ 2 : ℕ) : ℝ))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ => (1 + 1 / (m : ℝ)) ^ 2) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      simpa using (h0.const_add 1).pow 2
    have hlog : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hdiff : Tendsto (fun m : ℕ => Real.log ((m : ℝ) + 1) - Real.log (m : ℝ)) atTop (𝓝 0) :=
      (Real.tendsto_log_comp_add_sub_log 1).comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun m : ℕ => 1 + (Real.log ((m : ℝ) + 1) - Real.log (m : ℝ)) /
        Real.log (m : ℝ)) atTop (𝓝 1) := by
      simpa using (hdiff.div_atTop hlog).const_add 1
    have h := h1.mul h2
    rw [one_mul] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hlm : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    push_cast
    rw [Real.log_pow, Real.log_pow]
    field_simp
    ring
  have interp : ∀ {S : ℕ → ℝ}, Monotone S → (∀ x, 0 ≤ S x) → ∀ {L : ℝ},
      Tendsto (fun m : ℕ => S (m ^ 2) /
        (((m ^ 2 : ℕ) : ℝ) * Real.log ((m ^ 2 : ℕ) : ℝ))) atTop (𝓝 L) →
      Tendsto (fun x : ℕ => S x / ((x : ℝ) * Real.log x)) atTop (𝓝 L) := by
    intro S hS hS0 L h
    set F : ℕ → ℝ := fun x => (x : ℝ) * Real.log x with hF
    set r : ℕ → ℝ := fun m => S (m ^ 2) / F (m ^ 2) with hr
    set q : ℕ → ℝ := fun m => F ((m + 1) ^ 2) / F (m ^ 2) with hq
    have hr' : Tendsto r atTop (𝓝 L) := h
    have hq' : Tendsto q atTop (𝓝 1) := ratio_tendsto
    have hr1 : Tendsto (fun m => r (m + 1)) atTop (𝓝 L) := hr'.comp (tendsto_add_atTop_nat 1)
    have hlo : Tendsto (fun x => r (Nat.sqrt x) / q (Nat.sqrt x)) atTop (𝓝 L) := by
      simpa [Function.comp_def] using (hr'.div hq' one_ne_zero).comp tendsto_sqrt
    have hhi : Tendsto (fun x => r (Nat.sqrt x + 1) * q (Nat.sqrt x)) atTop (𝓝 L) := by
      simpa [Function.comp_def] using (hr1.mul hq').comp tendsto_sqrt
    have hev : ∀ᶠ x : ℕ in atTop, 2 ≤ Nat.sqrt x :=
      tendsto_sqrt.eventually (eventually_ge_atTop 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [hev] with x hx
      set m := Nat.sqrt x
      have hm2 : m ^ 2 ≤ x := Nat.sqrt_le' x
      have hx2 : x < (m + 1) ^ 2 := Nat.lt_succ_sqrt' x
      have h2m : 2 ≤ m ^ 2 := by nlinarith
      have hFm : 0 < F (m ^ 2) := F_pos h2m
      have hFx : 0 < F x := F_pos (h2m.trans hm2)
      have hFxM : F x ≤ F ((m + 1) ^ 2) := F_mono (by omega) hx2.le
      have heq : r m / q m = S (m ^ 2) / F ((m + 1) ^ 2) := by
        simp only [hr, hq]; field_simp
      rw [heq]
      calc S (m ^ 2) / F ((m + 1) ^ 2) ≤ S (m ^ 2) / F x :=
            div_le_div_of_nonneg_left (hS0 _) hFx hFxM
        _ ≤ S x / F x := div_le_div_of_nonneg_right (hS hm2) hFx.le
    · filter_upwards [hev] with x hx
      set m := Nat.sqrt x
      have hm2 : m ^ 2 ≤ x := Nat.sqrt_le' x
      have hx2 : x < (m + 1) ^ 2 := Nat.lt_succ_sqrt' x
      have h2m : 2 ≤ m ^ 2 := by nlinarith
      have hFm : 0 < F (m ^ 2) := F_pos h2m
      have hFx : 0 < F x := F_pos (h2m.trans hm2)
      have hFM : 0 < F ((m + 1) ^ 2) := F_pos (by nlinarith)
      have hFmx : F (m ^ 2) ≤ F x := F_mono (by omega) hm2
      have heq : r (m + 1) * q m = S ((m + 1) ^ 2) / F (m ^ 2) := by
        simp only [hr, hq]; field_simp
      rw [heq]
      calc S x / F x ≤ S ((m + 1) ^ 2) / F x := div_le_div_of_nonneg_right (hS hx2.le) hFx.le
        _ ≤ S ((m + 1) ^ 2) / F (m ^ 2) :=
            div_le_div_of_nonneg_left (hS0 _) hFm hFmx
  obtain ⟨c₀, hc₀, hlow'⟩ := hlow
  intro k hk
  obtain ⟨L, hL⟩ := hsq k hk
  have hS : Monotone (fun x : ℕ => ∑ n ∈ Icc 1 x, (g k n : ℝ)) := fun x y hxy =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hxy)
      (fun _ _ _ => by positivity)
  have hlim := interp hS (fun x => by positivity) hL
  have hge : ∀ᶠ x : ℕ in atTop,
      c₀ ≤ (∑ n ∈ Icc 1 x, (g k n : ℝ)) / ((x : ℝ) * Real.log x) := by
    filter_upwards [hlow', eventually_ge_atTop 2] with x hx hx2
    rw [le_div_iff₀ (F_pos hx2)]
    calc c₀ * ((x : ℝ) * Real.log x) = c₀ * x * Real.log x := by ring
      _ ≤ ∑ n ∈ Icc 1 x, (g 2 n : ℝ) := hx
      _ ≤ ∑ n ∈ Icc 1 x, (g k n : ℝ) :=
          Finset.sum_le_sum fun n _ => by exact_mod_cast g_two_le k n hk
  have hLpos : 0 < L := lt_of_lt_of_le hc₀ (ge_of_tendsto hlim hge)
  refine ⟨L, Asymptotics.isEquivalent_of_tendsto_one ?_⟩
  have h := hlim.div_const L
  rw [div_self hLpos.ne'] at h
  apply h.congr
  intro x
  simp only [Pi.div_apply]
  ring

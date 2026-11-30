-- Prove2me | solution 20 for GRH.centered_moebius_progression_bilinear_power_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T11:44:18.05523+00:00
-- url     : https://prove2.me/submissions/029c7706-3769-464e-b8d2-363fe95f8d18
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_b1.hex_f7.Thm_GRH_fixed_modulus_square_root_log_saving_and_quadratic_factorial_moebius_moments
import Theorems.hex_ab.hex_31.Thm_GRH_centered_power_bound_iff_summability_of_its_logarithmic_moments
import Theorems.hex_b2.hex_2b.Thm_GRH_centered_moebius_moment_series_iff_its_square_order_subseries
import Theorems.hex_ef.hex_31.Thm_GRH_finite_cutoff_square_moebius_moment_series_converges_below_one_half
import Definitions.hex_9e.hex_07.Def_GRH_MoebiusLogMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open GRH.LogMoments GRH.LogarithmicMoebius
open scoped Classical

private noncomputable def cutoff (k : ℕ) : ℕ := ⌊Real.exp (((k:ℝ)+1)^3)⌋₊+1
private noncomputable def finiteMoment (q : ℕ) [NeZero q] (a : ZMod q) (k : ℕ) : ℝ :=
  ⨆ n : Fin (cutoff k), coefficient q a k n.val

private theorem posCoeff (q : ℕ) [NeZero q] (a : ZMod q) (k n : ℕ) :
    0 ≤ coefficient q a k n := by
  unfold coefficient
  exact mul_nonneg (div_nonneg (abs_nonneg _) (by positivity)) (pow_nonneg (Real.log_nonneg (by simp)) _)

private theorem finBound {q : ℕ} [NeZero q] (a : ZMod q) (k : ℕ) (n : Fin (cutoff k)) :
    coefficient q a k n.val ≤ finiteMoment q a k :=
  le_ciSup (Set.finite_range (fun n : Fin (cutoff k) => coefficient q a k n.val)).bddAbove n

private theorem finPos {q : ℕ} [NeZero q] (a : ZMod q) (k : ℕ) : 0 ≤ finiteMoment q a k := by
  let zero : Fin (cutoff k) := ⟨0,by unfold cutoff;omega⟩
  exact (posCoeff q a k zero.val).trans (finBound a k zero)

-- For cutoffs above exp((k+1)^3), the square-root logarithmic estimate
-- dominates the kth power of the logarithm, up to an order-independent factor.
private theorem outside {c : ℝ} (hc : 0<c) (k n : ℕ) (hn : cutoff k≤n) :
    (Real.log ((n:ℝ)+1))^k ≤ Real.exp (12*(12/c)^5) * Real.exp (c*radius n) := by
  let L := scale n
  have hLone : 1≤L := by dsimp [L,scale];linarith [Real.log_nonneg (show 1≤(n:ℝ)+1 by simp)]
  have hL : 0<L := by linarith
  have hcut : Real.exp (((k:ℝ)+1)^3) ≤ (n:ℝ)+1 := by
    have hh := Nat.lt_floor_add_one (Real.exp (((k:ℝ)+1)^3))
    change ⌊Real.exp (((k:ℝ)+1)^3)⌋₊+1≤n at hn
    have he : (⌊Real.exp (((k:ℝ)+1)^3)⌋₊:ℝ)+1 ≤ n := by exact_mod_cast hn
    linarith only [hh,he]
  have hke : (k:ℝ)^3 ≤ L := by
    have hh := Real.log_le_log (Real.exp_pos _) hcut
    rw [Real.log_exp] at hh
    dsimp [L,scale]
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) k) (show (k:ℝ)≤(k:ℝ)+1 by linarith) 3,hh]
  let v := L^(1/12:ℝ)
  have hv : 0<v := Real.rpow_pos_of_pos hL _
  have hv12 : v^12=L := by
    dsimp [v];rw [←Real.rpow_natCast,←Real.rpow_mul hL.le];norm_num
  have hv6 : v^6=radius n := by
    apply (sq_eq_sq₀ (pow_nonneg hv.le _) (Real.sqrt_nonneg _)).mp
    rw [←pow_mul,show 6*2=12 by decide,hv12,Real.sq_sqrt hL.le]
  have hk : (k:ℝ)≤v^4 := by
    apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (pow_nonneg hv.le _) (by decide : (3:ℕ)≠0)).mp
    rw [←pow_mul,show (4:ℕ)*3=12 by decide,hv12];exact hke
  have hlog : Real.log L ≤ 12*v := by
    rw [←hv12,Real.log_pow]
    have hh := Real.log_le_sub_one_of_pos hv
    norm_num;linarith only [hh]
  have hex : (k:ℝ)*Real.log L ≤ 12*v^5 := by
    calc _ ≤ (v^4)*(12*v) := mul_le_mul hk hlog (Real.log_nonneg hLone) (pow_nonneg hv.le _)
      _ = _ := by ring
  have htop : 12*v^5 ≤ 12*(12/c)^5+c*v^6 := by
    by_cases hh : 12≤c*v
    · have hm := mul_le_mul_of_nonneg_right hh (pow_nonneg hv.le 5)
      have hb : 0≤12*(12/c)^5 := by positivity
      linarith only [hm,hb,show c*v*v^5=c*v^6 by ring]
    · have hsmall : v≤12/c := (le_div_iff₀ hc).2 (by linarith only [lt_of_not_ge hh,mul_comm v c])
      have hm := pow_le_pow_left₀ hv.le hsmall 5
      linarith only [hm,mul_nonneg hc.le (pow_nonneg hv.le 6)]
  calc _ ≤ L^k := pow_le_pow_left₀ (Real.log_nonneg (by simp)) (by dsimp [L,scale];linarith) k
    _ = Real.exp ((k:ℝ)*Real.log L) := by rw [Real.exp_nat_mul,Real.exp_log hL]
    _ ≤ _ := by rw [←Real.exp_add,←hv6];exact Real.exp_le_exp.mpr (hex.trans htop)

private theorem localize (q : ℕ) [NeZero q] (a : ZMod q) :
    ∃ D : ℝ, 0≤D ∧ ∀ k n : ℕ, coefficient q a k n ≤ finiteMoment q a k + D := by
  obtain ⟨c,hc,K,hK,_,hcenter,_⟩ :=
    GRH.fixed_modulus_square_root_log_saving_and_quadratic_factorial_moebius_moments q
  let A := Real.exp (12*(12/c)^5)
  have hA : 0≤A := (Real.exp_pos _).le
  refine ⟨A*K,mul_nonneg hA hK,?_⟩
  intro k n
  by_cases hi : n<cutoff k
  · exact (finBound a k ⟨n,hi⟩).trans (by linarith only [mul_nonneg hA hK])
  · let b := |GRH.centeredMoebiusBilinear q a n|/((n:ℝ)+1)
    have hb : 0≤b := div_nonneg (abs_nonneg _) (by positivity)
    have hw : b*Real.exp (c*radius n) ≤ K := by
      dsimp [b];rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0<(n:ℝ)+1)]
      exact hcenter a n
    change b*Real.log ((n:ℝ)+1)^k ≤ _
    calc _ ≤ b*(A*Real.exp (c*radius n)) := mul_le_mul_of_nonneg_left (outside hc k n (le_of_not_gt hi)) hb
      _ = A*(b*Real.exp (c*radius n)) := by ring
      _ ≤ A*K := mul_le_mul_of_nonneg_left hw hA
      _ ≤ _ := by linarith only [finPos a k]

theorem solution
    (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a) (σ : ℝ)
    (hhalf : (1 / 2 : ℝ) < σ) (hone : σ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      |GRH.centeredMoebiusBilinear q a N| ≤ C * ((N : ℝ) + 1) ^ σ := by
  have hb (r : ℕ) [NeZero r] (b : ZMod r) (k : ℕ) : BddAbove (Set.range (coefficient r b k)) := by
    obtain ⟨D,_,hD⟩ := localize r b
    exact ⟨finiteMoment r b k+D,fun _ ⟨n,hn⟩ => hn ▸ hD k n⟩
  have hsquare : ∀ (r : ℕ) [NeZero r] (b : ZMod r), IsUnit b → ∀ t : ℝ, 0<t → t<1/2 →
      Summable (fun j : ℕ => moment r b (j^2)*t^(j^2)/((j^2).factorial:ℝ)) := by
    intro r _ b hunit t ht ht2
    obtain ⟨D,hD,hall⟩ := localize r b
    have hfin : Summable (fun j : ℕ => finiteMoment r b (j^2)*t^(j^2)/((j^2).factorial:ℝ)) :=
      GRH.finite_cutoff_square_moebius_moment_series_converges_below_one_half r b hunit t ht ht2
    have ht1 : t<1 := by linarith
    have htail := (summable_geometric_of_lt_one ht.le ht1).mul_left D
    apply Summable.of_nonneg_of_le _ _ (hfin.add htail)
    · intro j
      have hp := (posCoeff r b (j^2) 0).trans (le_ciSup (hb r b (j^2)) 0)
      exact div_nonneg (mul_nonneg hp (pow_nonneg ht.le _)) (Nat.cast_nonneg _)
    · intro j
      have hm : moment r b (j^2) ≤ finiteMoment r b (j^2)+D := ciSup_le (hall (j^2))
      have hf : (1:ℝ) ≤ (j^2).factorial := by exact_mod_cast Nat.factorial_pos (j^2)
      have hp : t^(j^2) ≤ t^j := pow_le_pow_of_le_one ht.le ht1.le (by simpa [pow_two] using Nat.le_mul_self j)
      calc _ ≤ (finiteMoment r b (j^2)+D)*t^(j^2)/((j^2).factorial:ℝ) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm (pow_nonneg ht.le _)) (Nat.cast_nonneg _)
        _ = finiteMoment r b (j^2)*t^(j^2)/((j^2).factorial:ℝ) + (D*t^(j^2))/((j^2).factorial:ℝ) := by ring
        _ ≤ _ := by
          apply add_le_add_right
          exact (div_le_self (by positivity) hf).trans (mul_le_mul_of_nonneg_left hp hD)
  have hfull := GRH.centered_moebius_moment_series_iff_its_square_order_subseries.2 hsquare
  apply GRH.centered_power_bound_iff_summability_of_its_logarithmic_moments.2 _ q a ha σ hhalf hone
  exact fun r _ b hunit => ⟨hb r b,hfull r b hunit⟩

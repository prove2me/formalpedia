-- Prove2me | solution 1 for ExoticMean.Periodization.mean_interval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:19:58.518737+00:00
-- url     : https://prove2.me/submissions/d9d19f3d-00e4-49af-8b4d-31bbaa1e9869

module
public import Definitions.hex_bc.hex_2b.Def_ALCS_Examples_ExoticMean
public import Definitions.hex_1f.hex_c7.Def_ALCS_Examples_Periodization
public import Theorems.hex_6a.hex_59.Thm_ExoticMean_Periodization_TestFunction_periodize_ae
public import Theorems.hex_75.hex_46.Thm_ExoticMean_Periodization_periodize_add
public import Theorems.hex_90.hex_dc.Thm_ExoticMean_Periodization_mean_le
public import Theorems.hex_52.hex_a0.Thm_ExoticMean_Periodization_periodize_interval_shift
public import Theorems.hex_4a.hex_2b.Thm_ExoticMean_Periodization_interval_split
public import Theorems.hex_40.hex_ea.Thm_ExoticMean_Periodization_periodize_unit

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators
open ExoticMean ExoticMean.Periodization
namespace ExoticMean.Periodization
theorem _root_.solution (m : LinftyPer →L[ℝ] ℝ) (hpos : Positive m.toLinearMap)
    (h1 : m one = 1) (hT : ∀ a f, m (translate a f) = m f)
    (a b : ℝ) (hab : a ≤ b) : m (periodize (interval a b 1)) = b - a := by
  let q : ℝ → ℝ := fun t => m (periodize (interval 0 t 1))
  have q0 : q 0 = 0 := by
    have hz : periodize (interval 0 0 1) = 0 := by
      apply Subtype.ext
      apply Lp.ext
      filter_upwards [(interval 0 0 1).periodize_ae, Lp.coeFn_zero ℝ ∞ volume] with r hr hz
      change (periodize (interval 0 0 1)).val r = (0 : Ambient) r
      rw [hr, hz]
      simp [raw, interval, supportedInterval]
    simp [q, hz]
  have q1 : q 1 = 1 := by simpa [q, periodize_unit] using h1
  have qadd (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) : q (s + t) = q s + q t := by
    have hp := periodize_add (interval 0 (s + t) 1) (interval 0 s 1)
      (interval s (s + t) 1) (interval_split 0 s (s + t) hs (by linarith))
    dsimp [q]
    rw [hp, map_add, periodize_interval_shift s (s + t), hT]
    simp
  have qmono {s t : ℝ} (hst : s ≤ t) : q s ≤ q t := by
    apply mean_le m hpos
    apply Eventually.of_forall
    intro r
    change (Ioc 0 s).indicator (fun _ => (1 : ℝ)) r ≤
      (Ioc 0 t).indicator (fun _ => (1 : ℝ)) r
    by_cases hr : r ∈ Ioc 0 s
    · have ht : r ∈ Ioc 0 t := ⟨hr.1, hr.2.trans hst⟩
      simp [hr, ht]
    · simp [hr, indicator_nonneg (fun _ _ => zero_le_one)]
  have qmul (t : ℝ) (ht : 0 ≤ t) (n : ℕ) : q ((n : ℝ) * t) = n * q t := by
    induction n with
    | zero => simpa using q0
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        qadd _ _ (mul_nonneg (Nat.cast_nonneg _) ht) ht, ih]
      ring
  have qnat (n : ℕ) : q n = n := by simpa [q1] using qmul 1 (by norm_num) n
  have qeq (t : ℝ) (ht : 0 ≤ t) : q t = t := by
    have squeeze (n : ℕ) : |q t - t| * n ≤ 1 := by
      let k := ⌊(n : ℝ) * t⌋₊
      have hlow : (k : ℝ) ≤ (n : ℝ) * q t := by
        rw [← qnat k, ← qmul t ht n]
        exact qmono (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) ht))
      have hupp : (n : ℝ) * q t ≤ (k : ℝ) + 1 := by
        rw [← qmul t ht n, ← Nat.cast_succ k, ← qnat (k + 1)]
        apply qmono
        simpa [k] using (Nat.lt_floor_add_one ((n : ℝ) * t)).le
      have hk1 := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) ht)
      have hk2 := Nat.lt_floor_add_one ((n : ℝ) * t)
      change (k : ℝ) ≤ (n : ℝ) * t at hk1
      change (n : ℝ) * t < (k : ℝ) + 1 at hk2
      have heq : |q t - t| * (n : ℝ) = |(q t - t) * n| := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ (n : ℝ) from Nat.cast_nonneg n)]
      rw [heq]
      apply abs_le.mpr
      constructor <;> nlinarith
    by_contra hne
    have hd : 0 < |q t - t| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / |q t - t|)
    have hlarge := (div_lt_iff₀ hd).mp hn
    have hsmall := squeeze n
    nlinarith
  rw [periodize_interval_shift, hT]
  exact qeq (b - a) (sub_nonneg.mpr hab)
end ExoticMean.Periodization

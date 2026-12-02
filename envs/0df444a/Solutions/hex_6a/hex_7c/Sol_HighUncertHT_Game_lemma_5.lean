-- Prove2me | solution 1 for HighUncertHT.Game.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T09:20:13.894446+00:00
-- url     : https://prove2.me/submissions/9045dd89-14b0-4c48-a48b-f4a1f095cdcd

import Mathlib
import Definitions.hex_77.hex_69.Def_HighUncertHT_Game_Setting
import Definitions.hex_bd.hex_49.Def_HighUncertHT_Game_System
import Definitions.hex_58.hex_91.Def_HighUncertHT_Game_Strategy
import Definitions.hex_b7.hex_8d.Def_HighUncertHT_Game_Control
import Definitions.hex_f4.hex_5b.Def_HighUncertHT_Game_Priority
import Theorems.hex_b4.hex_86.Thm_HighUncertHT_Game_Kn_bounded
import Theorems.hex_65.hex_bd.Thm_HighUncertHT_Game_lemma_6_maximal
import Theorems.hex_c9.hex_f8.Thm_HighUncertHT_Game_betaStar_high_workload
import Theorems.hex_4a.hex_0f.Thm_HighUncertHT_Game_betaStar_admissible
import Theorems.hex_52.hex_25.Thm_HighUncertHT_Game_eq_32
import Theorems.hex_e4.hex_53.Thm_HighUncertHT_Game_ae_ctrlPath_mem_pathSpace

open MeasureTheory ProbabilityTheory Filter Topology Preorder
open scoped ENNReal

namespace HighUncertHT.Game.L5

variable {L : ℕ} (S : Setting L) (n : ℕ) (a : ControlPath L)

/-- centered partial sums `Σ_{i<m} (J_{i+1} - ξ_{i+1})` along a control path -/
noncomputable def Mc (ℓ : Fin L) (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range m, ((a i).2 ℓ - mean ((a i).1 ℓ))

lemma mean_eq {π : ProbabilityMeasure ℝ} {μℓ : ℝ} (hn : 1 ≤ n) :
    mean π = 1 / μℓ + drift π μℓ n / Real.sqrt n := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  unfold drift
  field_simp
  ring

lemma sum_decomp (hn : 1 ≤ n) (ℓ : Fin L) {m k : ℕ} (hkm : k ≤ m) :
    ∑ i ∈ Finset.Ico k m, (a i).2 ℓ = (Mc a ℓ m - Mc a ℓ k) + ((m : ℝ) - k) / S.μ ℓ +
      (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.Ico k m, drift ((a i).1 ℓ) (S.μ ℓ) n := by
  have h1 : Mc a ℓ m - Mc a ℓ k = ∑ i ∈ Finset.Ico k m, ((a i).2 ℓ - mean ((a i).1 ℓ)) := by
    unfold Mc; rw [Finset.sum_Ico_eq_sub _ hkm]
  have h2 : ∑ i ∈ Finset.Ico k m, mean ((a i).1 ℓ) = ((m : ℝ) - k) / S.μ ℓ +
      (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.Ico k m, drift ((a i).1 ℓ) (S.μ ℓ) n := by
    simp_rw [mean_eq n (μℓ := S.μ ℓ) hn, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
      nsmul_eq_mul, Finset.mul_sum]
    rw [Nat.cast_sub hkm]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_eq_inv_mul]
  rw [h1, add_assoc, ← h2, Finset.sum_sub_distrib]
  ring


lemma sum_drift_le {Bd : ℝ} (hd : ∀ i ℓ, |drift ((a i).1 ℓ) (S.μ ℓ) n| ≤ Bd) (ℓ : Fin L)
    (s : Finset ℕ) : |∑ i ∈ s, drift ((a i).1 ℓ) (S.μ ℓ) n| ≤ s.card * Bd := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ s, |drift ((a i).1 ℓ) (S.μ ℓ) n| ≤ ∑ _i ∈ s, Bd := Finset.sum_le_sum fun i _ => hd i ℓ
    _ = s.card * Bd := by simp

lemma B_mono {B : EffortPath L} (hB : LipSim B) {s s' : ℝ} (hs : 0 ≤ s) (hss : s ≤ s')
    (ℓ : Fin L) : B s ℓ ≤ B s' ℓ := by
  rcases eq_or_lt_of_le hss with rfl | hlt
  · exact le_rfl
  have h := ((hB.2 s s' hs hlt).1 ℓ).1
  have hd : 0 < s' - s := sub_pos.2 hlt
  have := mul_nonneg h hd.le
  rw [div_mul_cancel₀ _ hd.ne'] at this
  linarith

open Classical in
/-- departures with the monotone reading of the departure condition -/
noncomputable def depM (B : EffortPath L) (s : ℝ) (ℓ : Fin L) : ℕ :=
  ((Finset.range (⌊(n : ℝ) * s⌋₊ + 1)).filter
    (fun k : ℕ => arrivals n a ((k : ℝ) / n) ℓ ≤ n * B s ℓ)).sup id

lemma departures_eq {B : EffortPath L} (hB : LipSim B) {s : ℝ} (hs : 0 ≤ s) (ℓ : Fin L) :
    departures n a B s ℓ = depM n a B s ℓ := by
  classical
  unfold departures depM
  congr 1
  apply Finset.filter_congr
  intro k _
  constructor
  · rintro ⟨s', hs', h⟩
    exact h.trans (mul_le_mul_of_nonneg_left (B_mono hB hs'.1 hs'.2 ℓ) (Nat.cast_nonneg n))
  · intro h
    exact ⟨s, ⟨hs, le_rfl⟩, h⟩

lemma arrivals_nat (hn : 1 ≤ n) (ℓ : Fin L) (k : ℕ) :
    arrivals n a ((k : ℝ) / n) ℓ = ∑ i ∈ Finset.range k, (a i).2 ℓ := by
  have hnpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  unfold arrivals
  rw [mul_div_cancel₀ (k : ℝ) hnpos, Nat.floor_natCast]



/-- `n^{-1/2} max_{m ≤ ⌊nt⌋} |Mc m|` -/
noncomputable def Yc (ℓ : Fin L) (t : ℝ) : ℝ :=
  (Real.sqrt n)⁻¹ * (Finset.range (⌊(n : ℝ) * t⌋₊ + 1)).sup' Finset.nonempty_range_add_one
    (fun m => |Mc a ℓ m|)


lemma Yc_nonneg (ℓ : Fin L) (t : ℝ) : 0 ≤ Yc n a ℓ t :=
  mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))
    ((abs_nonneg _).trans (Finset.le_sup' (fun m => |Mc a ℓ m|) (Finset.mem_range.2 (Nat.succ_pos _))))

lemma abs_Mc_le (ℓ : Fin L) {t : ℝ} {m : ℕ} (hm : m ≤ ⌊(n : ℝ) * t⌋₊) (hn : 1 ≤ n) :
    (Real.sqrt n)⁻¹ * |Mc a ℓ m| ≤ Yc n a ℓ t := by
  unfold Yc
  exact mul_le_mul_of_nonneg_left
    (Finset.le_sup' (fun m => |Mc a ℓ m|) (Finset.mem_range.2 (Nat.lt_succ_of_le hm)))
    (inv_nonneg.2 (Real.sqrt_nonneg _))

/-! ### Covering windows by blocks -/

/-- oscillation of `M` over the block `[bK, bK + K]` -/
noncomputable def Zb (M : ℕ → ℝ) (K b : ℕ) : ℝ :=
  (Finset.range (K + 1)).sup' Finset.nonempty_range_add_one (fun m => |M (b * K + m) - M (b * K)|)

/-- maximal block oscillation over the blocks `b ≤ nb` -/
noncomputable def Zmax (M : ℕ → ℝ) (K nb : ℕ) : ℝ :=
  (Finset.range (nb + 1)).sup' Finset.nonempty_range_add_one (fun b => Zb M K b)

lemma Zb_ge (M : ℕ → ℝ) (K b m : ℕ) (hm : m ≤ K) :
    |M (b * K + m) - M (b * K)| ≤ Zb M K b :=
  Finset.le_sup' (fun m => |M (b * K + m) - M (b * K)|) (Finset.mem_range.2 (by omega))

lemma Zb_le_Zmax (M : ℕ → ℝ) (K nb b : ℕ) (hb : b ≤ nb) : Zb M K b ≤ Zmax M K nb :=
  Finset.le_sup' (fun b => Zb M K b) (Finset.mem_range.2 (by omega))

lemma window (M : ℕ → ℝ) {K N0 d N : ℕ} (hK : 1 ≤ K) (hdN : d ≤ N) (hN : N ≤ N0)
    (hNK : N - d ≤ K) : |M N - M d| ≤ 3 * Zmax M K (N0 / K + 1) := by
  set b := d / K with hb
  have hbN : b ≤ N0 / K := Nat.div_le_div_right (hdN.trans hN)
  have hdm := Nat.div_add_mod' d K
  have hmod := Nat.mod_lt d (show K > 0 by omega)
  set P := b * K with hP
  have hP1 : P ≤ d := by omega
  have hP2 : d < P + K := by omega
  have hZ0 : 0 ≤ Zb M K b := (abs_nonneg _).trans (Zb_ge M K b 0 (Nat.zero_le _))
  have hZb := Zb_le_Zmax M K (N0 / K + 1) b (by omega)
  have hZb1 := Zb_le_Zmax M K (N0 / K + 1) (b + 1) (by omega)
  have hd' : |M d - M P| ≤ Zb M K b := by
    have := Zb_ge M K b (d - P) (by omega)
    rwa [show P + (d - P) = d by omega] at this
  rcases le_or_gt N (P + K) with h | h
  · have hN' : |M N - M P| ≤ Zb M K b := by
      have := Zb_ge M K b (N - P) (by omega)
      rwa [show P + (N - P) = N by omega] at this
    calc |M N - M d| ≤ |M N - M P| + |M d - M P| := by
          have := abs_sub_le (M N) (M P) (M d)
          rw [abs_sub_comm (M P) (M d)] at this
          exact this
      _ ≤ 3 * Zmax M K (N0 / K + 1) := by linarith
  · have hP' : (b + 1) * K = P + K := by rw [hP]; ring
    have hN' : |M N - M (P + K)| ≤ Zb M K (b + 1) := by
      have := Zb_ge M K (b + 1) (N - (P + K)) (by omega)
      rwa [hP', show P + K + (N - (P + K)) = N by omega] at this
    have hK' : |M (P + K) - M P| ≤ Zb M K b := Zb_ge M K b K le_rfl
    calc |M N - M d| ≤ |M N - M (P + K)| + |M (P + K) - M P| + |M d - M P| := by
          have := abs_sub_le (M N) (M (P + K)) (M d)
          have := abs_sub_le (M (P + K)) (M P) (M d)
          rw [abs_sub_comm (M P) (M d)] at this
          linarith
      _ ≤ 3 * Zmax M K (N0 / K + 1) := by linarith


section meas

variable {S} {n} (f : AdversaryControl S n)

instance law_isProb : IsProbabilityMeasure f.law := by
  unfold AdversaryControl.law; infer_instance

lemma kmap (m : ℕ) (x : (i : Finset.Iic m) → (Fin L → ℝ)) (ℓ : Fin L) :
    (f.kernel m x).map (fun y => y ℓ) = (f.policy m x ℓ : Measure ℝ) := by
  classical
  rw [f.kernel_eq]
  rw [show (fun y : Fin L → ℝ => y ℓ) = Function.eval ℓ from rfl, Measure.pi_map_eval]
  simp

lemma measurable_mean (m : ℕ) (ℓ : Fin L) :
    Measurable (fun x : (i : Finset.Iic m) → (Fin L → ℝ) => mean (f.policy m x ℓ)) := by
  have h : Measurable (fun x : (i : Finset.Iic m) → (Fin L → ℝ) =>
      ∫⁻ y, ENNReal.ofReal (y ℓ) ∂(f.kernel m x)) :=
    Measurable.lintegral_kernel (ENNReal.measurable_ofReal.comp (measurable_pi_apply ℓ))
  convert h.ennreal_toReal using 1
  funext x
  have hnn : ∀ᵐ z ∂(f.policy m x ℓ : Measure ℝ), 0 ≤ z := by
    rw [ae_iff]
    have : {z : ℝ | ¬ 0 ≤ z} = Set.Iio 0 := by ext z; simp
    rw [this]
    exact S.cls_support n ℓ _ (f.policy_mem m x ℓ)
  rw [show (∫⁻ y, ENNReal.ofReal (y ℓ) ∂(f.kernel m x)) =
      ∫⁻ z, ENNReal.ofReal z ∂(f.policy m x ℓ : Measure ℝ) by
    rw [← kmap f m x ℓ, lintegral_map ENNReal.measurable_ofReal (measurable_pi_apply ℓ)],
    mean, integral_eq_lintegral_of_nonneg_ae hnn aestronglyMeasurable_id]

lemma measurable_Mc (ℓ : Fin L) (m : ℕ) : Measurable (fun ω => Mc (f.ctrlPath ω) ℓ m) := by
  unfold Mc
  refine Finset.measurable_sum _ fun i _ => ?_
  have h1 : Measurable (fun ω : ℕ → Fin L → ℝ => ω (i + 1) ℓ) :=
    (measurable_pi_apply ℓ).comp (measurable_pi_apply (i + 1))
  have h2 : Measurable (fun ω : ℕ → Fin L → ℝ => mean (f.policy i (frestrictLe i ω) ℓ)) :=
    (measurable_mean f i ℓ).comp (measurable_frestrictLe i)
  exact h1.sub h2


lemma measurable_Zb (ℓ : Fin L) (K b : ℕ) :
    Measurable (fun ω => Zb (Mc (f.ctrlPath ω) ℓ) K b) := by
  unfold Zb
  exact Finset.measurable_range_sup'' fun m _ =>
    ((measurable_Mc f ℓ (b * K + m)).sub (measurable_Mc f ℓ (b * K))).abs

lemma Zb_eq (ℓ : Fin L) (K b : ℕ) (ω : ℕ → Fin L → ℝ) :
    Zb (Mc (f.ctrlPath ω) ℓ) K b = (Finset.range (K + 1)).sup' Finset.nonempty_range_add_one
      (fun m => |∑ i ∈ Finset.Ico (b * K) (b * K + m),
        ((f.ctrlPath ω i).2 ℓ - mean ((f.ctrlPath ω i).1 ℓ))|) := by
  unfold Zb Mc
  congr 1; funext m
  rw [Finset.sum_Ico_eq_sub _ (by omega)]

/-- Markov's inequality on one block, from the fourth-moment bound (32). -/
lemma prob_block {c : ℝ} (hc : ∀ (f : AdversaryControl S n) (ℓ : Fin L) (s K : ℕ),
      ∫⁻ ω, ENNReal.ofReal (((Finset.range (K + 1)).sup' Finset.nonempty_range_add_one
        (fun m => |∑ i ∈ Finset.Ico s (s + m),
          ((f.ctrlPath ω i).2 ℓ - mean ((f.ctrlPath ω i).1 ℓ))|)) ^ 4) ∂(f.law)
        ≤ ENNReal.ofReal (c * ((K : ℝ) + 1) ^ 2))
    (ℓ : Fin L) (K b : ℕ) {x : ℝ} (hx : 0 < x) :
    f.law {ω | x ≤ Zb (Mc (f.ctrlPath ω) ℓ) K b} ≤
      ENNReal.ofReal (c * ((K : ℝ) + 1) ^ 2) / ENNReal.ofReal (x ^ 4) := by
  have hsub : {ω | x ≤ Zb (Mc (f.ctrlPath ω) ℓ) K b} ⊆
      {ω | ENNReal.ofReal (x ^ 4) ≤ ENNReal.ofReal (Zb (Mc (f.ctrlPath ω) ℓ) K b ^ 4)} := by
    intro ω hω
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hx.le hω 4)
  refine (measure_mono hsub).trans ?_
  refine (meas_ge_le_lintegral_div
    (ENNReal.measurable_ofReal.comp ((measurable_Zb f ℓ K b).pow_const 4)).aemeasurable
    (by simp; positivity) ENNReal.ofReal_ne_top).trans ?_
  gcongr
  simp_rw [Zb_eq f ℓ K b]
  exact hc f ℓ (b * K) K

lemma E2_bound {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ (f : AdversaryControl S n) (ℓ : Fin L) (s K : ℕ),
      ∫⁻ ω, ENNReal.ofReal (((Finset.range (K + 1)).sup' Finset.nonempty_range_add_one
        (fun m => |∑ i ∈ Finset.Ico s (s + m),
          ((f.ctrlPath ω i).2 ℓ - mean ((f.ctrlPath ω i).1 ℓ))|)) ^ 4) ∂(f.law)
        ≤ ENNReal.ofReal (c * ((K : ℝ) + 1) ^ 2))
    (ℓ : Fin L) (K nb : ℕ) {x : ℝ} (hx : 0 < x) :
    f.law (⋃ b ∈ Finset.range (nb + 1), {ω | x ≤ Zb (Mc (f.ctrlPath ω) ℓ) K b}) ≤
      ENNReal.ofReal (((nb + 1 : ℕ) : ℝ) * (c * ((K : ℝ) + 1) ^ 2) / x ^ 4) := by
  refine (measure_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum fun b _ => prob_block f hc ℓ K b hx).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq; congr 1; ring

lemma measurable_Yc (ℓ : Fin L) (t : ℝ) : Measurable (fun ω => Yc n (f.ctrlPath ω) ℓ t) := by
  unfold Yc
  exact measurable_const.mul (Finset.measurable_range_sup'' fun k _ =>
    (measurable_Mc f ℓ k).abs)

lemma Yc_le_supNorm (hn : 1 ≤ n) (ℓ : Fin L) {t : ℝ} (ω : ℕ → Fin L → ℝ) :
    ENNReal.ofReal (Yc n (f.ctrlPath ω) ℓ t) ≤
      supNorm (fun s => (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range ⌊(n : ℝ) * s⌋₊,
        ((f.ctrlPath ω i).2 ℓ - mean ((f.ctrlPath ω i).1 ℓ))) t := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases ht : 0 ≤ t
  swap
  · push Not at ht
    have h0 : ⌊(n : ℝ) * t⌋₊ = 0 := Nat.floor_eq_zero.2 (by nlinarith)
    have : Yc n (f.ctrlPath ω) ℓ t = 0 := by
      unfold Yc
      apply mul_eq_zero_of_right
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun m hm => ?_
        rw [Finset.mem_range, h0] at hm
        have : m = 0 := by omega
        subst this
        simp [Mc]
      · exact (abs_nonneg _).trans (Finset.le_sup' (fun m => |Mc (f.ctrlPath ω) ℓ m|)
          (Finset.mem_range.2 (Nat.succ_pos _)))
    rw [this, ENNReal.ofReal_zero]
    exact zero_le
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_range_add_one
    (n := ⌊(n : ℝ) * t⌋₊)) (fun m => |Mc (f.ctrlPath ω) ℓ m|)
  unfold Yc
  rw [hmax]
  rw [Finset.mem_range, Nat.lt_succ_iff] at hm
  have hs0 : (0 : ℝ) ≤ m / n := by positivity
  have hst : (m : ℝ) / n ≤ t := by
    rw [div_le_iff₀ hnpos]
    have := Nat.floor_le (mul_nonneg hnpos.le ht)
    have : (m : ℝ) ≤ ⌊(n : ℝ) * t⌋₊ := by exact_mod_cast hm
    nlinarith
  refine le_trans ?_ (le_iSup₂ (f := fun s (_ : s ∈ Set.Icc (0 : ℝ) t) =>
    ENNReal.ofReal |(Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range ⌊(n : ℝ) * s⌋₊,
      ((f.ctrlPath ω i).2 ℓ - mean ((f.ctrlPath ω i).1 ℓ))|) ((m : ℝ) / n) ⟨hs0, hst⟩)
  apply ENNReal.ofReal_le_ofReal
  rw [mul_div_cancel₀ (m : ℝ) hnpos.ne', Nat.floor_natCast, abs_mul,
    abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  rfl

end meas


lemma sum_high (f : Fin L → ℝ) :
    ∑ ℓ, f ℓ = f S.first + ∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ ≠ S.first), f ℓ := by
  rw [Finset.filter_ne' Finset.univ S.first, Finset.add_sum_erase _ _ (Finset.mem_univ _)]

lemma card_high_le : ((Finset.univ.filter (fun ℓ : Fin L => ℓ ≠ S.first)).card : ℝ) ≤ L := by
  have := Finset.card_filter_le (Finset.univ : Finset (Fin L)) (fun ℓ => ℓ ≠ S.first)
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact_mod_cast this

/-- Pathwise content of Lemma 5: on the good event the high-priority workload is at most
`3(L+1)x + 1 + 1/µ¹ + Bd`. -/
lemma pw5 (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) {Bd : ℝ} (hBd : 0 ≤ Bd)
    (hd : ∀ i ℓ, |drift ((a i).1 ℓ) (S.μ ℓ) n| ≤ Bd) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    {K : ℕ} (hK : 1 ≤ K) {x Y : ℝ}
    (hZ : ∀ ℓ, Zmax (Mc a ℓ) K ((⌊(n : ℝ) * t₀⌋₊ + 1) / K + 1) < x)
    (hY : ∀ ℓ, ∀ k ≤ ⌊(n : ℝ) * t₀⌋₊, |Mc a ℓ k| < Y)
    (hdr : (Real.sqrt n)⁻¹ * L * Bd ≤ 1 / (2 * S.μ S.first))
    (hYK : 2 * L * Y ≤ K / (2 * S.μ S.first))
    {s : ℝ} (hs : s ∈ Set.Icc 0 t₀) :
    ∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ ≠ S.first), workload n a (betaStar S n a) s ℓ ≤
      3 * (L + 1) * x + (1 + 1 / S.μ S.first + Bd) := by
  classical
  set H := Finset.univ.filter (fun ℓ : Fin L => ℓ ≠ S.first) with hH
  set μ1 := S.μ S.first with hμ1
  have hμ1 : 0 < μ1 := S.μ_pos _
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  have hs1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  set r := (Real.sqrt n)⁻¹ with hr
  have hr0 : 0 < r := inv_pos.2 hsq
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ hs1
  set N0 := ⌊(n : ℝ) * t₀⌋₊ with hN0
  set nb := (N0 + 1) / K + 1 with hnb
  obtain ⟨j, i, hjN, hiN, hU⟩ := betaStar_high_workload S n hn a ha s hs.1
  set N := ⌊(n : ℝ) * s⌋₊ with hN
  have hNN0 : N ≤ N0 := Nat.floor_le_floor (mul_le_mul_of_nonneg_left hs.2 hnpos.le)
  have hx0 : 0 ≤ x := by
    have := hZ S.first
    have h0 : 0 ≤ Zmax (Mc a S.first) K nb :=
      (abs_nonneg _).trans ((Zb_ge _ K 0 0 (Nat.zero_le _)).trans (Zb_le_Zmax _ K nb 0 (Nat.zero_le _)))
    linarith
  -- decomposition of the high-priority arrivals in the window
  have hdec : ∀ ℓ, ∑ k ∈ Finset.Ico j N, (a k).2 ℓ = (Mc a ℓ N - Mc a ℓ j) + ((N : ℝ) - j) / S.μ ℓ +
      r * ∑ k ∈ Finset.Ico j N, drift ((a k).1 ℓ) (S.μ ℓ) n := fun ℓ => sum_decomp S n a hn ℓ hjN
  have hheavy : ∑ ℓ ∈ H, (S.μ ℓ)⁻¹ = 1 - 1 / μ1 := by
    have := sum_high (S := S) (fun ℓ => (S.μ ℓ)⁻¹)
    rw [S.heavy] at this
    rw [one_div]; linarith
  have hdrift : ∀ ℓ, |r * ∑ k ∈ Finset.Ico j N, drift ((a k).1 ℓ) (S.μ ℓ) n| ≤ r * (((N : ℝ) - j) * Bd) := by
    intro ℓ
    rw [abs_mul, abs_of_pos hr0]
    have := sum_drift_le S n a hd ℓ (Finset.Ico j N)
    rw [Nat.card_Ico, Nat.cast_sub hjN] at this
    exact mul_le_mul_of_nonneg_left this hr0.le
  have hNj : (0 : ℝ) ≤ (N : ℝ) - j := by
    have : (j : ℝ) ≤ N := by exact_mod_cast hjN
    linarith
  have hsumdec : ∑ ℓ ∈ H, ∑ k ∈ Finset.Ico j N, (a k).2 ℓ ≤
      ∑ ℓ ∈ H, (Mc a ℓ N - Mc a ℓ j) + ((N : ℝ) - j) * (1 - 1 / μ1) + ((N : ℝ) - j) / (2 * μ1) := by
    have e1 : ∑ ℓ ∈ H, ∑ k ∈ Finset.Ico j N, (a k).2 ℓ = ∑ ℓ ∈ H, (Mc a ℓ N - Mc a ℓ j) +
        ((N : ℝ) - j) * ∑ ℓ ∈ H, (S.μ ℓ)⁻¹ +
        ∑ ℓ ∈ H, r * ∑ k ∈ Finset.Ico j N, drift ((a k).1 ℓ) (S.μ ℓ) n := by
      rw [Finset.sum_congr rfl fun ℓ _ => hdec ℓ, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.mul_sum]
      congr 2
    have e2 : ∑ ℓ ∈ H, r * ∑ k ∈ Finset.Ico j N, drift ((a k).1 ℓ) (S.μ ℓ) n ≤
        ((N : ℝ) - j) / (2 * μ1) := by
      calc ∑ ℓ ∈ H, r * ∑ k ∈ Finset.Ico j N, drift ((a k).1 ℓ) (S.μ ℓ) n
          ≤ ∑ ℓ ∈ H, r * (((N : ℝ) - j) * Bd) :=
            Finset.sum_le_sum fun ℓ _ => (le_abs_self _).trans (hdrift ℓ)
        _ = (H.card : ℝ) * (r * (((N : ℝ) - j) * Bd)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (L : ℝ) * (r * (((N : ℝ) - j) * Bd)) :=
            mul_le_mul_of_nonneg_right (card_high_le (S := S)) (by positivity)
        _ = (r * L * Bd) * ((N : ℝ) - j) := by ring
        _ ≤ 1 / (2 * μ1) * ((N : ℝ) - j) := mul_le_mul_of_nonneg_right hdr hNj
        _ = ((N : ℝ) - j) / (2 * μ1) := by ring
    rw [e1, hheavy]; linarith
  -- the window term
  have hwin : ∑ ℓ ∈ H, (Mc a ℓ N - Mc a ℓ j) - ((N : ℝ) - j) / (2 * μ1) ≤ 3 * L * x := by
    rcases le_or_gt (N - j) K with hNK | hNK
    · have h1 : ∀ ℓ ∈ H, Mc a ℓ N - Mc a ℓ j ≤ 3 * x := by
        intro ℓ _
        have := window (Mc a ℓ) hK hjN (hNN0.trans (Nat.le_succ _)) hNK
        have h2 := hZ ℓ
        have := (le_abs_self _).trans this
        linarith
      have h3 : ∑ ℓ ∈ H, (Mc a ℓ N - Mc a ℓ j) ≤ (H.card : ℝ) * (3 * x) := by
        have := Finset.sum_le_sum h1
        rwa [Finset.sum_const, nsmul_eq_mul] at this
      have h4 : (H.card : ℝ) * (3 * x) ≤ L * (3 * x) :=
        mul_le_mul_of_nonneg_right (card_high_le (S := S)) (by positivity)
      have h5 : 0 ≤ ((N : ℝ) - j) / (2 * μ1) := by positivity
      linarith
    · have h1 : ∀ ℓ ∈ H, Mc a ℓ N - Mc a ℓ j ≤ 2 * Y := by
        intro ℓ _
        have hN' := hY ℓ N hNN0
        have hj' := hY ℓ j (hjN.trans hNN0)
        have := abs_sub (Mc a ℓ N) (Mc a ℓ j)
        have := le_abs_self (Mc a ℓ N - Mc a ℓ j)
        linarith
      have hY0 : 0 ≤ Y := (abs_nonneg _).trans (hY S.first 0 (Nat.zero_le _)).le
      have h3 : ∑ ℓ ∈ H, (Mc a ℓ N - Mc a ℓ j) ≤ (H.card : ℝ) * (2 * Y) := by
        have := Finset.sum_le_sum h1
        rwa [Finset.sum_const, nsmul_eq_mul] at this
      have h4 : (H.card : ℝ) * (2 * Y) ≤ L * (2 * Y) :=
        mul_le_mul_of_nonneg_right (card_high_le (S := S)) (by positivity)
      have h5 : (K : ℝ) / (2 * μ1) ≤ ((N : ℝ) - j) / (2 * μ1) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have : K ≤ N - j := hNK.le
        have : ((N - j : ℕ) : ℝ) = (N : ℝ) - j := Nat.cast_sub hjN
        have : (K : ℝ) ≤ ((N - j : ℕ) : ℝ) := by exact_mod_cast hNK.le
        linarith
      have h6 : 0 ≤ 3 * L * x := by positivity
      nlinarith
  -- the type-1 job
  have hJ1 : (a i).2 S.first ≤ 3 * x + 1 / μ1 + Bd := by
    have e : (a i).2 S.first = (Mc a S.first (i + 1) - Mc a S.first i) + mean ((a i).1 S.first) := by
      simp only [Mc, Finset.sum_range_succ]; ring
    have hw := window (Mc a S.first) hK (Nat.le_succ i) (by omega : i + 1 ≤ N0 + 1) (by omega)
    have hz := hZ S.first
    have hmean : mean ((a i).1 S.first) ≤ 1 / μ1 + Bd := by
      rw [mean_eq n hn (μℓ := S.μ S.first)]
      have h1 := (le_abs_self _).trans (hd i S.first)
      have : drift ((a i).1 S.first) (S.μ S.first) n / Real.sqrt n ≤ Bd := by
        rw [div_le_iff₀ hsq]; nlinarith
      linarith
    have := (le_abs_self _).trans hw
    linarith
  have hU' : ∑ ℓ ∈ H, workload n a (betaStar S n a) s ℓ ≤
      ∑ ℓ ∈ H, (Mc a ℓ N - Mc a ℓ j) - ((N : ℝ) - j) / (2 * μ1) + 1 + (a i).2 S.first := by
    have : ((N : ℝ) - j) * (1 - 1 / μ1) + ((N : ℝ) - j) / (2 * μ1) - ((N : ℝ) - j) =
        -(((N : ℝ) - j) / (2 * μ1)) := by field_simp; ring
    linarith
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  nlinarith


/-! ### Real asymptotics, in terms of `p = n^{1/4}` -/

lemma asympZ {c t₀ ε η : ℝ} (hc : 0 ≤ c) (ht : 0 < t₀) (hε : 0 < ε) (hη : 0 < η) (L : ℕ) :
    ∃ R : ℝ, ∀ n : ℕ, 1 ≤ n → R ≤ Real.sqrt (Real.sqrt n) →
      (L : ℝ) * ((((⌊(n : ℝ) * t₀⌋₊ + 1) / (⌊Real.sqrt (Real.sqrt n) ^ 3⌋₊ + 1) + 1 + 1 : ℕ) : ℝ)
        * (c * (((⌊Real.sqrt (Real.sqrt n) ^ 3⌋₊ + 1 : ℕ) : ℝ) + 1) ^ 2)
        / (ε * Real.sqrt n / (8 * ((L : ℝ) + 1))) ^ 4) ≤ η := by
  set A := 8 * ((L : ℝ) + 1) with hA
  have hA0 : 0 < A := by positivity
  set G := (L : ℝ) * c * (8 * t₀ + 40) * A ^ 4 / ε ^ 4 with hG
  have hG0 : 0 ≤ G := by positivity
  refine ⟨G / η + 1, fun n hn hR => ?_⟩
  set p := Real.sqrt (Real.sqrt n) with hp
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hq1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have hp1 : 1 ≤ p := Real.one_le_sqrt.2 hq1
  have hp0 : 0 < p := by linarith
  have hpq : p ^ 2 = Real.sqrt n := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hpn : p ^ 4 = n := by
    rw [show p ^ 4 = (p ^ 2) ^ 2 by ring, hpq, Real.sq_sqrt hnpos.le]
  set K := ⌊p ^ 3⌋₊ + 1 with hK
  have hp3 : 1 ≤ p ^ 3 := one_le_pow₀ hp1
  have hKle : (K : ℝ) ≤ 2 * p ^ 3 := by
    rw [hK]; push_cast; linarith [Nat.floor_le (show 0 ≤ p ^ 3 by positivity)]
  have hK1 : (1 : ℝ) ≤ K := by rw [hK]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌊p ^ 3⌋₊]
  have hKpos : (0 : ℝ) < K := by linarith
  set N0 := ⌊(n : ℝ) * t₀⌋₊ with hN0
  have hN0le : (N0 : ℝ) + 1 ≤ p ^ 4 * t₀ + 1 := by
    rw [hpn]; linarith [Nat.floor_le (show 0 ≤ (n : ℝ) * t₀ by positivity)]
  have hcnt : (((N0 + 1) / K + 1 + 1 : ℕ) : ℝ) ≤ (p ^ 4 * t₀ + 1) / K + 2 := by
    have hdiv : (((N0 + 1) / K : ℕ) : ℝ) ≤ ((N0 + 1 : ℕ) : ℝ) / K := Nat.cast_div_le
    push_cast at hdiv ⊢
    have : ((N0 : ℝ) + 1) / K ≤ (p ^ 4 * t₀ + 1) / K := div_le_div_of_nonneg_right hN0le hKpos.le
    linarith
  have hprod : (((N0 + 1) / K + 1 + 1 : ℕ) : ℝ) * ((K : ℝ) + 1) ^ 2 ≤ (8 * t₀ + 40) * p ^ 7 := by
    have h1 : ((K : ℝ) + 1) ^ 2 ≤ 4 * (K : ℝ) ^ 2 := by nlinarith
    have h2 := mul_le_mul hcnt h1 (by positivity) (by positivity)
    have h3 : ((p ^ 4 * t₀ + 1) / K + 2) * (4 * (K : ℝ) ^ 2) =
        4 * (p ^ 4 * t₀ + 1) * K + 8 * (K : ℝ) ^ 2 := by field_simp; ring
    have h4 : 4 * (p ^ 4 * t₀ + 1) * K ≤ 4 * (p ^ 4 * t₀ + 1) * (2 * p ^ 3) :=
      mul_le_mul_of_nonneg_left hKle (by positivity)
    have h5 : (K : ℝ) ^ 2 ≤ (2 * p ^ 3) ^ 2 := pow_le_pow_left₀ hKpos.le hKle 2
    have h6 : p ^ 3 ≤ p ^ 7 := pow_le_pow_right₀ hp1 (by norm_num)
    have h7 : p ^ 6 ≤ p ^ 7 := pow_le_pow_right₀ hp1 (by norm_num)
    have e : (2 * p ^ 3) ^ 2 = 4 * p ^ 6 := by ring
    have e2 : 4 * (p ^ 4 * t₀ + 1) * (2 * p ^ 3) = 8 * t₀ * p ^ 7 + 8 * p ^ 3 := by ring
    nlinarith
  have hx : (ε * Real.sqrt n / A) ^ 4 = ε ^ 4 * p ^ 8 / A ^ 4 := by
    rw [← hpq, div_pow, mul_pow]; ring
  rw [hx]
  have hden : 0 < ε ^ 4 * p ^ 8 / A ^ 4 := by positivity
  have hGp : G ≤ η * p := by
    have : G / η ≤ p := by linarith
    rwa [div_le_iff₀ hη, mul_comm] at this
  rw [mul_div_assoc', div_le_iff₀ hden]
  calc (L : ℝ) * ((((N0 + 1) / K + 1 + 1 : ℕ) : ℝ) * (c * ((K : ℝ) + 1) ^ 2))
      = (L : ℝ) * c * ((((N0 + 1) / K + 1 + 1 : ℕ) : ℝ) * ((K : ℝ) + 1) ^ 2) := by ring
    _ ≤ (L : ℝ) * c * ((8 * t₀ + 40) * p ^ 7) := mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = G * p ^ 7 * (ε ^ 4 / A ^ 4) := by rw [hG]; field_simp
    _ ≤ (η * p) * p ^ 7 * (ε ^ 4 / A ^ 4) := by gcongr
    _ = η * (ε ^ 4 * p ^ 8 / A ^ 4) := by ring

lemma asympY {c t₀ μ1 η : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t₀) (hμ : 0 < μ1) (hη : 0 < η) {L : ℕ}
    (hL : 1 ≤ L) :
    ∃ R : ℝ, ∀ n : ℕ, 1 ≤ n → R ≤ Real.sqrt (Real.sqrt n) →
      (L : ℝ) * (c * t₀ / (((⌊Real.sqrt (Real.sqrt n) ^ 3⌋₊ + 1 : ℕ) : ℝ) / (4 * μ1 * L)
        * (Real.sqrt n)⁻¹) ^ 2) ≤ η := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  set G := (L : ℝ) * c * t₀ * (4 * μ1 * L) ^ 2 with hG
  have hG0 : 0 ≤ G := by positivity
  refine ⟨G / η + 1, fun n hn hR => ?_⟩
  set p := Real.sqrt (Real.sqrt n) with hp
  have hq1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have hp1 : 1 ≤ p := Real.one_le_sqrt.2 hq1
  have hp0 : 0 < p := by linarith
  have hpq : p ^ 2 = Real.sqrt n := Real.sq_sqrt (Real.sqrt_nonneg _)
  set K := ⌊p ^ 3⌋₊ + 1 with hK
  have hKge : p ^ 3 ≤ (K : ℝ) := by
    rw [hK]; push_cast; exact (Nat.lt_floor_add_one _).le
  set Y := (K : ℝ) / (4 * μ1 * L) * (Real.sqrt n)⁻¹ with hY
  have hYge : p / (4 * μ1 * L) ≤ Y := by
    rw [hY, ← hpq]
    have : p / (4 * μ1 * L) = p ^ 3 / (4 * μ1 * L) * (p ^ 2)⁻¹ := by field_simp
    rw [this]
    gcongr
  have hY0 : 0 < p / (4 * μ1 * L) := by positivity
  have hY2 : (p / (4 * μ1 * L)) ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ hY0.le hYge 2
  have hGp : G ≤ η * p := by
    have : G / η ≤ p := by linarith
    rwa [div_le_iff₀ hη, mul_comm] at this
  have hYpos : 0 < Y ^ 2 := by nlinarith
  rw [mul_div_assoc', div_le_iff₀ hYpos]
  have hp2 : p ≤ p ^ 2 := by nlinarith
  calc (L : ℝ) * (c * t₀) = G / (4 * μ1 * L) ^ 2 := by rw [hG]; field_simp
    _ ≤ η * p / (4 * μ1 * L) ^ 2 := by gcongr
    _ ≤ η * p ^ 2 / (4 * μ1 * L) ^ 2 := by gcongr
    _ = η * (p / (4 * μ1 * L)) ^ 2 := by ring
    _ ≤ η * Y ^ 2 := by gcongr


/-! ### The good event -/

lemma good_implies (hn : 1 ≤ n) (ha : a ∈ pathSpace S n) {Bd : ℝ} (hBd : 0 ≤ Bd)
    (hd : ∀ i ℓ, |drift ((a i).1 ℓ) (S.μ ℓ) n| ≤ Bd) {t₀ ε : ℝ} (ht₀ : 0 ≤ t₀)
    {K : ℕ} (hK : 1 ≤ K) {x Y : ℝ}
    (hZ : ∀ ℓ, Zmax (Mc a ℓ) K ((⌊(n : ℝ) * t₀⌋₊ + 1) / K + 1) < x)
    (hY : ∀ ℓ, ∀ k ≤ ⌊(n : ℝ) * t₀⌋₊, |Mc a ℓ k| < Y)
    (hdr : (Real.sqrt n)⁻¹ * L * Bd ≤ 1 / (2 * S.μ S.first))
    (hYK : 2 * L * Y ≤ K / (2 * S.μ S.first))
    (hsmall : 3 * (L + 1) * x + (1 + 1 / S.μ S.first + Bd) ≤ ε * Real.sqrt n) :
    supNorm (fun s => ∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ ≠ S.first),
      scaledWorkload n a (betaStar S n a) s ℓ) t₀ ≤ ENNReal.ofReal ε := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  have hr0 : 0 < (Real.sqrt n)⁻¹ := inv_pos.2 hsq
  have hadm := betaStar_admissible S n hn
  refine iSup₂_le fun s hs => ENNReal.ofReal_le_ofReal ?_
  show |∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ ≠ S.first), scaledWorkload n a (betaStar S n a) s ℓ| ≤ ε
  have hpw := pw5 S n a hn ha hBd hd ht₀ hK hZ hY hdr hYK hs
  have hnn : 0 ≤ ∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ ≠ S.first),
      workload n a (betaStar S n a) s ℓ :=
    Finset.sum_nonneg fun ℓ _ => hadm.2.2.1 a ha s hs.1 ℓ
  have he : ∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ ≠ S.first), scaledWorkload n a (betaStar S n a) s ℓ
      = (Real.sqrt n)⁻¹ * ∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ ≠ S.first),
          workload n a (betaStar S n a) s ℓ := by
    rw [Finset.mul_sum]; rfl
  rw [he, abs_of_nonneg (mul_nonneg hr0.le hnn)]
  calc (Real.sqrt n)⁻¹ * ∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ ≠ S.first),
          workload n a (betaStar S n a) s ℓ
      ≤ (Real.sqrt n)⁻¹ * (ε * Real.sqrt n) :=
        mul_le_mul_of_nonneg_left (hpw.trans hsmall) hr0.le
    _ = ε := by field_simp

section meas2

variable {S} {n} (f : AdversaryControl S n)

lemma probY (hn : 1 ≤ n) (ℓ : Fin L) {c t₀ : ℝ}
    (hc : ∫⁻ ω, supNorm (fun s => (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range ⌊(n : ℝ) * s⌋₊,
          ((f.ctrlPath ω i).2 ℓ - mean ((f.ctrlPath ω i).1 ℓ))) t₀ ^ 2 ∂f.law ≤
        ENNReal.ofReal (c * t₀))
    {y : ℝ} (hy : 0 < y) :
    f.law {ω | y ≤ Yc n (f.ctrlPath ω) ℓ t₀} ≤ ENNReal.ofReal (c * t₀ / y ^ 2) := by
  have hsub : {ω | y ≤ Yc n (f.ctrlPath ω) ℓ t₀} ⊆
      {ω | ENNReal.ofReal (y ^ 2) ≤ ENNReal.ofReal (Yc n (f.ctrlPath ω) ℓ t₀) ^ 2} := by
    intro ω hω
    rw [Set.mem_setOf_eq, ENNReal.ofReal_pow hy.le]
    exact pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal hω) 2
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div
    ((ENNReal.measurable_ofReal.comp (measurable_Yc f ℓ t₀)).pow_const 2).aemeasurable
    (by simp; positivity) ENNReal.ofReal_ne_top).trans ?_)
  have h1 : ∫⁻ ω, ENNReal.ofReal (Yc n (f.ctrlPath ω) ℓ t₀) ^ 2 ∂f.law ≤ ENNReal.ofReal (c * t₀) :=
    (lintegral_mono fun ω => pow_le_pow_left₀ zero_le (Yc_le_supNorm f hn ℓ ω) 2).trans hc
  refine (ENNReal.div_le_div_right h1 _).trans ?_
  rw [← ENNReal.ofReal_div_of_pos (by positivity)]

end meas2

end HighUncertHT.Game.L5

lemma sum_fin_const {L : ℕ} (c : ℝ) (hc : 0 ≤ c) :
    ∑ _ℓ : Fin L, ENNReal.ofReal c = ENNReal.ofReal ((L : ℝ) * c) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

open HighUncertHT.Game HighUncertHT.Game.L5 in
theorem solution {L : ℕ} (S : Setting L) (f : (n : ℕ) → AdversaryControl S n)
    (t₀ : ℝ) (ht₀ : 0 < t₀) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (f n).law {ω | ENNReal.ofReal ε < supNorm (fun s =>
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ ≠ S.first),
          scaledWorkload n ((f n).ctrlPath ω) (betaStar S n ((f n).ctrlPath ω)) s ℓ) t₀})
      atTop (𝓝 0) := by
  obtain ⟨c6, hc6⟩ := lemma_6_maximal S
  obtain ⟨c32, hc32⟩ := eq_32 S
  obtain ⟨B0, hB0⟩ := Kn_bounded S
  set Bd := max B0 0 with hBd
  have hBd0 : 0 ≤ Bd := le_max_right _ _
  set μ1 := S.μ S.first with hμ1def
  have hμ1 : 0 < μ1 := S.μ_pos _
  have hL1 : 1 ≤ L := S.one_le_L
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
  set c' := max c32 0
  have hc' : 0 ≤ c' := le_max_right _ _
  have hc32' : ∀ (n : ℕ) (g : AdversaryControl S n) (ℓ' : Fin L) (s' K' : ℕ),
      ∫⁻ ω, ENNReal.ofReal (((Finset.range (K' + 1)).sup' Finset.nonempty_range_add_one
        (fun m => |∑ i ∈ Finset.Ico s' (s' + m),
          ((g.ctrlPath ω i).2 ℓ' - mean ((g.ctrlPath ω i).1 ℓ'))|)) ^ 4) ∂(g.law)
        ≤ ENNReal.ofReal (c' * ((K' : ℝ) + 1) ^ 2) := fun n g ℓ' s' K' =>
    (hc32 n g ℓ' s' K').trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left c32 0) (by positivity)))
  set c6' := max c6 0
  have hc6' : 0 ≤ c6' := le_max_right _ _
  set C0 := 1 + 1 / μ1 + Bd with hC0
  have hC00 : 0 ≤ C0 := by positivity
  rw [ENNReal.tendsto_nhds_zero]
  intro e he
  rcases eq_or_ne e ⊤ with rfl | hetop
  · exact Eventually.of_forall fun _ => le_top
  set η := e.toReal with hη
  have hη0 : 0 < η := ENNReal.toReal_pos he.ne' hetop
  have hηe : ENNReal.ofReal η = e := ENNReal.ofReal_toReal hetop
  obtain ⟨R1, hR1⟩ := asympZ (c := c') (η := η / 2) hc' ht₀ hε (by positivity) L
  obtain ⟨R2, hR2⟩ := asympY (c := c6') (η := η / 2) hc6' ht₀.le hμ1 (by positivity) hL1
  set R := max (max R1 R2) (max (2 * μ1 * L * Bd) (max (2 * C0 / ε) 1)) with hR
  refine eventually_atTop.2 ⟨⌈R ^ 4⌉₊ + 1, fun n hnN => ?_⟩
  have hn : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set q := Real.sqrt n with hq
  set p := Real.sqrt q with hp
  have hq1 : 1 ≤ q := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have hp1 : 1 ≤ p := Real.one_le_sqrt.2 hq1
  have hpq : p ^ 2 = q := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hpleq : p ≤ q := by nlinarith
  have hR0 : 0 ≤ R := (zero_le_one).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hRp : R ≤ p := by
    have h1 : R ^ 4 ≤ n := by
      have := Nat.le_ceil (R ^ 4)
      have : ((⌈R ^ 4⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈R ^ 4⌉₊ ≤ n)
      linarith
    have h2 := Real.sqrt_le_sqrt h1
    rw [show R ^ 4 = (R ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)] at h2
    have h3 := Real.sqrt_le_sqrt h2
    rw [Real.sqrt_sq hR0] at h3
    exact h3
  have hR1p : R1 ≤ p := (le_max_left _ _).trans ((le_max_left _ _).trans hRp)
  have hR2p : R2 ≤ p := (le_max_right _ _).trans ((le_max_left _ _).trans hRp)
  have hR3p : 2 * μ1 * L * Bd ≤ q :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans hRp)).trans hpleq
  have hR4p : 2 * C0 / ε ≤ q :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hRp))).trans hpleq
  have hq0 : 0 < q := by linarith
  set r := q⁻¹ with hr
  have hr0 : 0 < r := inv_pos.2 hq0
  set K := ⌊p ^ 3⌋₊ + 1 with hK
  have hK1 : 1 ≤ K := by omega
  set N0 := ⌊(n : ℝ) * t₀⌋₊ with hN0
  set nb := (N0 + 1) / K + 1 with hnb
  set x := ε * q / (8 * ((L : ℝ) + 1)) with hx
  have hx0 : 0 < x := by positivity
  set Y := (K : ℝ) / (4 * μ1 * L) with hY
  set y := Y * r with hy
  have hY0 : 0 < Y := by
    have : (0 : ℝ) < K := by exact_mod_cast hK1
    positivity
  have hy0 : 0 < y := mul_pos hY0 hr0
  have hdr : r * L * Bd ≤ 1 / (2 * μ1) := by
    rw [div_le_iff₀ hε] at hR4p
    have : 2 * μ1 * L * Bd ≤ q := hR3p
    rw [hr, le_div_iff₀ (by positivity)]
    have : q⁻¹ * L * Bd * (2 * μ1) = (2 * μ1 * L * Bd) / q := by field_simp
    rw [this, div_le_one hq0]; exact hR3p
  have hYK : 2 * L * Y ≤ K / (2 * μ1) := by
    rw [hY]; apply le_of_eq; field_simp; ring
  have hsmall : 3 * (L + 1) * x + C0 ≤ ε * q := by
    have h1 : 3 * (L + 1) * x = 3 * (ε * q) / 8 := by rw [hx]; field_simp
    have h2 : C0 ≤ ε * q / 2 := by
      rw [div_le_iff₀ hε] at hR4p
      linarith
    rw [h1]
    have : 0 ≤ ε * q := by positivity
    linarith
  -- events
  set Nc := {ω | (f n).ctrlPath ω ∉ pathSpace S n} with hNc
  set EZ := ⋃ ℓ : Fin L, ⋃ b ∈ Finset.range (nb + 1),
    {ω | x ≤ Zb (Mc ((f n).ctrlPath ω) ℓ) K b} with hEZ
  set EY := ⋃ ℓ : Fin L, {ω | y ≤ Yc n ((f n).ctrlPath ω) ℓ t₀} with hEY
  have hsub : {ω | ENNReal.ofReal ε < supNorm (fun s =>
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ ≠ S.first),
          scaledWorkload n ((f n).ctrlPath ω) (betaStar S n ((f n).ctrlPath ω)) s ℓ) t₀} ⊆
      Nc ∪ EZ ∪ EY := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, not_or] at hcon
    obtain ⟨⟨hpath, h1⟩, h2⟩ := hcon
    rw [hNc, Set.mem_setOf_eq, not_not] at hpath
    rw [hEZ, Set.mem_iUnion] at h1
    push Not at h1
    rw [hEY, Set.mem_iUnion] at h2
    push Not at h2
    set A := (f n).ctrlPath ω with hA
    have hd : ∀ i ℓ', |drift ((A i).1 ℓ') (S.μ ℓ') n| ≤ Bd := fun i ℓ' =>
      ((hB0 n ℓ' (drift ((A i).1 ℓ') (S.μ ℓ') n, halfVar ((A i).1 ℓ'))
        ⟨_, (hpath i).1 ℓ', rfl⟩).1).trans (le_max_left _ _)
    have hZ : ∀ ℓ, Zmax (Mc A ℓ) K nb < x := by
      intro ℓ
      have := h1 ℓ
      rw [Set.mem_iUnion₂] at this
      push Not at this
      unfold Zmax
      rw [Finset.sup'_lt_iff]
      intro b hb
      have h3 := this b hb
      simp only [Set.mem_setOf_eq, not_le] at h3
      exact h3
    have hYb : ∀ ℓ, ∀ k ≤ N0, |Mc A ℓ k| < Y := by
      intro ℓ k hk
      have h3 := h2 ℓ
      simp only [Set.mem_setOf_eq, not_le] at h3
      have h4 := abs_Mc_le n A ℓ (t := t₀) hk hn
      rw [← hq, ← hr] at h4
      have : r * |Mc A ℓ k| < r * Y := by rw [mul_comm r Y]; linarith
      exact lt_of_mul_lt_mul_left this hr0.le
    have hgood := good_implies S n A hn hpath hBd0 hd (ε := ε) ht₀.le hK1 hZ hYb
      (by rw [← hq, ← hr]; exact hdr) hYK (by rw [← hq]; exact hsmall)
    exact absurd hω (not_lt.2 hgood)
  have hNc0 : (f n).law Nc = 0 := by
    have := ae_ctrlPath_mem_pathSpace S n (f n)
    rw [ae_iff] at this
    exact this
  have hEZb : (f n).law EZ ≤ ENNReal.ofReal (η / 2) := by
    refine (measure_iUnion_fintype_le _ _).trans ?_
    refine (Finset.sum_le_sum fun ℓ _ => E2_bound (f n) hc' (hc32' n) ℓ K nb hx0).trans ?_
    rw [sum_fin_const _ (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hR1 n hn hR1p)
  have hEYb : (f n).law EY ≤ ENNReal.ofReal (η / 2) := by
    refine (measure_iUnion_fintype_le _ _).trans ?_
    refine (Finset.sum_le_sum fun ℓ _ => probY (f n) hn ℓ (c := c6') ?_ hy0).trans ?_
    · exact (hc6 n hn t₀ ht₀.le (f n) ℓ).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left c6 0) ht₀.le))
    rw [sum_fin_const _ (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hR2 n hn hR2p)
  calc (f n).law {ω | ENNReal.ofReal ε < supNorm (fun s =>
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ => ℓ ≠ S.first),
          scaledWorkload n ((f n).ctrlPath ω) (betaStar S n ((f n).ctrlPath ω)) s ℓ) t₀}
      ≤ (f n).law (Nc ∪ EZ ∪ EY) := measure_mono hsub
    _ ≤ (f n).law Nc + (f n).law EZ + (f n).law EY :=
        (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
    _ ≤ 0 + ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := by
        rw [hNc0]; gcongr
    _ = e := by
        rw [zero_add, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves, hηe]

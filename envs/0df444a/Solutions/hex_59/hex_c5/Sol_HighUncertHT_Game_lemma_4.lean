-- Prove2me | solution 1 for HighUncertHT.Game.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T09:01:25.747152+00:00
-- url     : https://prove2.me/submissions/f68a09e1-08eb-4e1f-9dda-9b2772d488e4

import Mathlib
import Definitions.hex_77.hex_69.Def_HighUncertHT_Game_Setting
import Definitions.hex_bd.hex_49.Def_HighUncertHT_Game_System
import Definitions.hex_58.hex_91.Def_HighUncertHT_Game_Strategy
import Definitions.hex_b7.hex_8d.Def_HighUncertHT_Game_Control
import Theorems.hex_b4.hex_86.Thm_HighUncertHT_Game_Kn_bounded
import Theorems.hex_fb.hex_5a.Thm_HighUncertHT_Game_lemma_3
import Theorems.hex_52.hex_25.Thm_HighUncertHT_Game_eq_32
import Theorems.hex_e4.hex_53.Thm_HighUncertHT_Game_ae_ctrlPath_mem_pathSpace
import Theorems.hex_19.hex_c4.Thm_HighUncertHT_Game_aemeasurable_supNorm

open MeasureTheory ProbabilityTheory Filter Topology Preorder
open scoped ENNReal

namespace HighUncertHT.Game.L4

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



/-- Pathwise snapshot estimate (proof of Lemma 4, (34)): if the queue at time `s` is at most `K`
and every window of length `≤ K` of the centered sums oscillates by at most `Z`, then
`|Q - µ W| ≤ 2µZ + µ n^{-1/2} K Bd + 1 + µ Bd`. -/
lemma snapshot (hn : 1 ≤ n) {Bd : ℝ} (hBd : 0 ≤ Bd)
    (hd : ∀ i ℓ, |drift ((a i).1 ℓ) (S.μ ℓ) n| ≤ Bd) (hJ : ∀ i ℓ, 0 ≤ (a i).2 ℓ)
    {B : EffortPath L} (hB : LipSim B) {s : ℝ} (hs0 : 0 ≤ s) (ℓ : Fin L)
    (hW : 0 ≤ workload n a B s ℓ) {K : ℕ} (hQ : queue n a B s ℓ ≤ K) {Z : ℝ}
    (hZ : ∀ d N : ℕ, d ≤ N → N ≤ ⌊(n : ℝ) * s⌋₊ → N - d ≤ K → |Mc a ℓ N - Mc a ℓ d| ≤ Z) :
    |queue n a B s ℓ - S.μ ℓ * workload n a B s ℓ| ≤
      2 * S.μ ℓ * Z + S.μ ℓ * ((Real.sqrt n)⁻¹ * (K * Bd)) + 1 + S.μ ℓ * Bd := by
  classical
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  have hs1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  set r := (Real.sqrt n)⁻¹ with hr
  have hr0 : 0 < r := inv_pos.2 hsq
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ hs1
  have hμ := S.μ_pos ℓ
  set N := ⌊(n : ℝ) * s⌋₊ with hN
  set D := depM n a B s ℓ with hD
  have hZ0 : 0 ≤ Z := (abs_nonneg _).trans (hZ N N le_rfl le_rfl (by omega))
  set F := (Finset.range (N + 1)).filter
    (fun k : ℕ => arrivals n a ((k : ℝ) / n) ℓ ≤ n * B s ℓ) with hF
  have hBs : 0 ≤ B s ℓ := by
    have := B_mono hB le_rfl hs0 ℓ
    rw [hB.1 ℓ] at this; exact this
  have h0F : 0 ∈ F := by
    rw [hF, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [arrivals_nat n a hn ℓ 0]
    simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  obtain ⟨i0, hi0, hi0eq⟩ := Finset.exists_mem_eq_sup F ⟨0, h0F⟩ id
  have hDeq : D = i0 := by rw [hD]; unfold depM; rw [← hF]; exact hi0eq
  have hDF : D ∈ F := hDeq ▸ hi0
  rw [hF, Finset.mem_filter, Finset.mem_range, arrivals_nat n a hn ℓ D] at hDF
  have hDle : D ≤ N := by omega
  have hq : queue n a B s ℓ = (N : ℝ) - D := by
    unfold queue
    rw [departures_eq n a hB hs0 ℓ, ← hD, ← hN, Nat.cast_sub hDle]
  have hWeq : workload n a B s ℓ = ∑ i ∈ Finset.range N, (a i).2 ℓ - n * B s ℓ := rfl
  rcases eq_or_lt_of_le hDle with hDN | hDN
  · -- the queue is empty and so is the workload
    have hW0 : workload n a B s ℓ = 0 := by
      rw [hWeq]; rw [hDN] at hDF; linarith [hDF.2]
    rw [hq, hW0, hDN]
    simp only [sub_self, mul_zero, abs_zero]
    have : 0 ≤ S.μ ℓ * (r * (K * Bd)) := by positivity
    have : 0 ≤ S.μ ℓ * Bd := by positivity
    have : 0 ≤ 2 * S.μ ℓ * Z := by positivity
    linarith
  have hk : D + 1 ≤ N := hDN
  have hknot : ¬ (∑ i ∈ Finset.range (D + 1), (a i).2 ℓ ≤ n * B s ℓ) := by
    intro h
    have hmem : D + 1 ∈ F := by
      rw [hF, Finset.mem_filter, Finset.mem_range, arrivals_nat n a hn ℓ (D + 1)]
      exact ⟨by omega, h⟩
    have : D + 1 ≤ D := by
      rw [hD]; unfold depM; rw [← hF]; exact Finset.le_sup (f := id) hmem
    omega
  rw [Finset.sum_range_succ] at hknot
  push Not at hknot
  set j := (n : ℝ) * B s ℓ - ∑ i ∈ Finset.range D, (a i).2 ℓ with hj
  have hj0 : 0 ≤ j := by rw [hj]; linarith [hDF.2]
  have hjJ : j < (a D).2 ℓ := by rw [hj]; linarith
  have hJD : (a D).2 ℓ = (Mc a ℓ (D + 1) - Mc a ℓ D) + mean ((a D).1 ℓ) := by
    simp only [Mc, Finset.sum_range_succ]; ring
  have hmean : mean ((a D).1 ℓ) ≤ 1 / S.μ ℓ + Bd := by
    rw [mean_eq n hn (μℓ := S.μ ℓ)]
    have h1 := (le_abs_self _).trans (hd D ℓ)
    have : drift ((a D).1 ℓ) (S.μ ℓ) n / Real.sqrt n ≤ Bd := by
      rw [div_le_iff₀ hsq]; nlinarith
    linarith
  have hZ1 : |Mc a ℓ (D + 1) - Mc a ℓ D| ≤ Z := by
    refine hZ D (D + 1) (by omega) hk ?_
    have : (1 : ℝ) ≤ K := by
      have : (1 : ℝ) ≤ (N : ℝ) - D := by
        have : ((D + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hk
        push_cast at this; linarith
      linarith [hq ▸ hQ]
    have : 1 ≤ K := by exact_mod_cast this
    omega
  have hZN : |Mc a ℓ N - Mc a ℓ D| ≤ Z := by
    refine hZ D N hDle le_rfl ?_
    have : ((N - D : ℕ) : ℝ) ≤ K := by rw [Nat.cast_sub hDle, ← hq]; exact hQ
    exact_mod_cast this
  have hsplit : ∑ i ∈ Finset.range N, (a i).2 ℓ =
      ∑ i ∈ Finset.range D, (a i).2 ℓ + ∑ i ∈ Finset.Ico D N, (a i).2 ℓ := by
    rw [Finset.sum_Ico_eq_sub _ hDle]; ring
  have hdec := sum_decomp S n a hn ℓ hDle
  have hdrift := sum_drift_le S n a hd ℓ (Finset.Ico D N)
  rw [Nat.card_Ico, Nat.cast_sub hDle, ← hq] at hdrift
  set dr := ∑ i ∈ Finset.Ico D N, drift ((a i).1 ℓ) (S.μ ℓ) n with hdr
  rw [← hr] at hdec
  have hWexp : workload n a B s ℓ =
      (Mc a ℓ N - Mc a ℓ D) + ((N : ℝ) - D) / S.μ ℓ + r * dr - j := by
    rw [hWeq, hsplit, hdec, hj]; ring
  have hkey : queue n a B s ℓ - S.μ ℓ * workload n a B s ℓ =
      -(S.μ ℓ * (Mc a ℓ N - Mc a ℓ D)) - S.μ ℓ * (r * dr) + S.μ ℓ * j := by
    rw [hWexp, hq]; field_simp; ring
  rw [hkey]
  have hrdr : |r * dr| ≤ r * (K * Bd) := by
    rw [abs_mul, abs_of_pos hr0]
    refine mul_le_mul_of_nonneg_left (hdrift.trans ?_) hr0.le
    exact mul_le_mul_of_nonneg_right hQ hBd
  have hjb : j ≤ Z + 1 / S.μ ℓ + Bd := by
    have := (le_abs_self (Mc a ℓ (D + 1) - Mc a ℓ D)).trans hZ1
    linarith
  have e1 : |S.μ ℓ * (Mc a ℓ N - Mc a ℓ D)| ≤ S.μ ℓ * Z := by
    rw [abs_mul, abs_of_pos hμ]; exact mul_le_mul_of_nonneg_left hZN hμ.le
  have e2 : |S.μ ℓ * (r * dr)| ≤ S.μ ℓ * (r * (K * Bd)) := by
    rw [abs_mul, abs_of_pos hμ]; exact mul_le_mul_of_nonneg_left hrdr hμ.le
  have e3 : |S.μ ℓ * j| ≤ S.μ ℓ * Z + 1 + S.μ ℓ * Bd := by
    rw [abs_mul, abs_of_pos hμ, abs_of_nonneg hj0]
    have := mul_le_mul_of_nonneg_left hjb hμ.le
    rw [mul_add, mul_add, mul_one_div_cancel hμ.ne'] at this
    linarith
  calc |-(S.μ ℓ * (Mc a ℓ N - Mc a ℓ D)) - S.μ ℓ * (r * dr) + S.μ ℓ * j|
      ≤ |S.μ ℓ * (Mc a ℓ N - Mc a ℓ D)| + |S.μ ℓ * (r * dr)| + |S.μ ℓ * j| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        refine (abs_sub _ _).trans ?_
        rw [abs_neg]
    _ ≤ 2 * S.μ ℓ * Z + S.μ ℓ * (r * (K * Bd)) + 1 + S.μ ℓ * Bd := by linarith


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


/-! ### The real asymptotics -/

lemma asymp {c t₀ lam ε μ η : ℝ} (hc : 0 ≤ c) (ht : 0 < t₀) (hlam : 0 ≤ lam) (hε : 0 < ε)
    (hμ : 0 < μ) (hη : 0 < η) :
    ∃ R : ℝ, ∀ n : ℕ, 1 ≤ n → R ≤ Real.sqrt n →
      ((⌊(n : ℝ) * t₀⌋₊ / (⌊lam * Real.sqrt n⌋₊ + 1) + 1 + 1 : ℕ) : ℝ) *
        (c * (((⌊lam * Real.sqrt n⌋₊ + 1 : ℕ) : ℝ) + 1) ^ 2) /
          (ε * Real.sqrt n / (12 * μ)) ^ 4 ≤ η := by
  set G0 := 4 * t₀ * (lam + 1) + 8 * (lam + 1) ^ 2 with hG0
  have hG00 : 0 ≤ G0 := by positivity
  set A := c * G0 * (12 * μ) ^ 4 / ε ^ 4 with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨A / η + 1, fun n hn hR => ?_⟩
  set q := Real.sqrt n with hq
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hq1 : 1 ≤ q := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have hq0 : 0 < q := by linarith
  have hqq : q ^ 2 = n := Real.sq_sqrt hnpos.le
  set K := ⌊lam * q⌋₊ + 1 with hK
  have hK1 : (1 : ℝ) ≤ K := by rw [hK]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌊lam * q⌋₊]
  have hKle : (K : ℝ) ≤ (lam + 1) * q := by
    rw [hK]; push_cast
    have := Nat.floor_le (show 0 ≤ lam * q by positivity)
    nlinarith
  set N0 := ⌊(n : ℝ) * t₀⌋₊ with hN0
  have hN0le : (N0 : ℝ) ≤ q ^ 2 * t₀ := by rw [hqq]; exact Nat.floor_le (by positivity)
  have hdiv : ((N0 / K : ℕ) : ℝ) ≤ (N0 : ℝ) / K := Nat.cast_div_le
  have hcnt : ((N0 / K + 1 + 1 : ℕ) : ℝ) ≤ q ^ 2 * t₀ / K + 2 := by
    push_cast
    have : (N0 : ℝ) / K ≤ q ^ 2 * t₀ / K := div_le_div_of_nonneg_right hN0le (by linarith)
    linarith
  have hKpos : (0 : ℝ) < K := by linarith
  have hprod : ((N0 / K + 1 + 1 : ℕ) : ℝ) * ((K : ℝ) + 1) ^ 2 ≤ G0 * q ^ 3 := by
    have h1 : ((K : ℝ) + 1) ^ 2 ≤ 4 * (K : ℝ) ^ 2 := by nlinarith
    have h2 : ((N0 / K + 1 + 1 : ℕ) : ℝ) * ((K : ℝ) + 1) ^ 2 ≤
        (q ^ 2 * t₀ / K + 2) * (4 * (K : ℝ) ^ 2) :=
      mul_le_mul hcnt h1 (by positivity) (by positivity)
    have h3 : (q ^ 2 * t₀ / K + 2) * (4 * (K : ℝ) ^ 2) = 4 * q ^ 2 * t₀ * K + 8 * (K : ℝ) ^ 2 := by
      field_simp; ring
    have h4 : 4 * q ^ 2 * t₀ * K ≤ 4 * q ^ 2 * t₀ * ((lam + 1) * q) :=
      mul_le_mul_of_nonneg_left hKle (by positivity)
    have h5 : (K : ℝ) ^ 2 ≤ ((lam + 1) * q) ^ 2 := pow_le_pow_left₀ hKpos.le hKle 2
    have h6 : 8 * ((lam + 1) * q) ^ 2 ≤ 8 * (lam + 1) ^ 2 * q ^ 3 := by
      have : q ^ 2 ≤ q ^ 3 := pow_le_pow_right₀ hq1 (by norm_num)
      nlinarith [sq_nonneg (lam + 1)]
    have h7 : G0 * q ^ 3 = 4 * q ^ 2 * t₀ * ((lam + 1) * q) + 8 * (lam + 1) ^ 2 * q ^ 3 := by
      rw [hG0]; ring
    linarith
  have hx : (ε * q / (12 * μ)) ^ 4 = ε ^ 4 * q ^ 4 / (12 * μ) ^ 4 := by
    rw [div_pow, mul_pow]
  rw [hx]
  have hden : 0 < ε ^ 4 * q ^ 4 / (12 * μ) ^ 4 := by positivity
  rw [div_le_iff₀ hden]
  have hAq : A ≤ η * q := by
    have : A / η ≤ q := by linarith
    rwa [div_le_iff₀ hη, mul_comm] at this
  calc ((N0 / K + 1 + 1 : ℕ) : ℝ) * (c * ((K : ℝ) + 1) ^ 2)
      = c * (((N0 / K + 1 + 1 : ℕ) : ℝ) * ((K : ℝ) + 1) ^ 2) := by ring
    _ ≤ c * (G0 * q ^ 3) := mul_le_mul_of_nonneg_left hprod hc
    _ = A * q ^ 3 * (ε ^ 4 / (12 * μ) ^ 4) := by
        rw [hA]; field_simp
    _ ≤ (η * q) * q ^ 3 * (ε ^ 4 / (12 * μ) ^ 4) := by gcongr
    _ = η * (ε ^ 4 * q ^ 4 / (12 * μ) ^ 4) := by ring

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

end meas


/-- The pathwise content of Lemma 4: on the good event the snapshot error is `< ε`. -/
lemma pathwise (hn : 1 ≤ n) {Bd : ℝ} (hBd0 : 0 ≤ Bd)
    (hd : ∀ i ℓ', |drift ((a i).1 ℓ') (S.μ ℓ') n| ≤ Bd) (hJ : ∀ i ℓ', 0 ≤ (a i).2 ℓ')
    {Bp : EffortPath L} (hLip : LipSim Bp)
    (hnonneg : ∀ s : ℝ, 0 ≤ s → ∀ ℓ', 0 ≤ workload n a Bp s ℓ')
    {t₀ lam ε : ℝ} (hlam0 : 0 ≤ lam) (hε : 0 < ε) (ℓ : Fin L)
    (h1 : supNorm (fun s => scaledTotalQueue n a Bp s) t₀ ≤ ENNReal.ofReal lam)
    (hZmax : Zmax (Mc a ℓ) (⌊lam * Real.sqrt n⌋₊ + 1)
      (⌊(n : ℝ) * t₀⌋₊ / (⌊lam * Real.sqrt n⌋₊ + 1) + 1) < ε * Real.sqrt n / (12 * S.μ ℓ))
    (hthr : S.μ ℓ * (lam + 1) * Bd + 1 + S.μ ℓ * Bd ≤ ε * Real.sqrt n / 4) :
    supNorm (fun s => scaledQueue n a Bp s ℓ - S.μ ℓ * scaledWorkload n a Bp s ℓ) t₀ <
      ENNReal.ofReal ε := by
  set μ := S.μ ℓ with hμdef
  have hμ : 0 < μ := S.μ_pos ℓ
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set q := Real.sqrt n with hq
  have hq1 : 1 ≤ q := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have hq0 : 0 < q := by linarith
  set r := (Real.sqrt n)⁻¹ with hr
  have hr0 : 0 < r := inv_pos.2 hq0
  have hrq : r * q = 1 := inv_mul_cancel₀ hq0.ne'
  set K := ⌊lam * q⌋₊ + 1 with hK
  set N0 := ⌊(n : ℝ) * t₀⌋₊ with hN0
  set nb := N0 / K + 1 with hnb
  set x := ε * q / (12 * μ) with hx
  have hx0 : 0 < x := by positivity
  have hK1 : 1 ≤ K := by omega
  have hrK : r * K ≤ lam + 1 := by
    have : (K : ℝ) ≤ lam * q + 1 := by
      rw [hK]; push_cast; linarith [Nat.floor_le (show 0 ≤ lam * q by positivity)]
    have := mul_le_mul_of_nonneg_left this hr0.le
    have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ hq1
    nlinarith
  set A := a
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) t₀,
      ENNReal.ofReal |scaledQueue n A Bp s ℓ - μ * scaledWorkload n A Bp s ℓ| ≤
        ENNReal.ofReal (3 * ε / 4) := by
    intro s hs
    apply ENNReal.ofReal_le_ofReal
    -- queue bound from E1
    have hQtot : scaledTotalQueue n A Bp s ≤ lam := by
      have h3 : ENNReal.ofReal |scaledTotalQueue n A Bp s| ≤ ENNReal.ofReal lam :=
        (le_iSup₂ (f := fun s _ => ENNReal.ofReal |scaledTotalQueue n A Bp s|) s hs).trans h1
      rw [ENNReal.ofReal_le_ofReal_iff hlam0] at h3
      exact (le_abs_self _).trans h3
    have hQnn : ∀ ℓ', 0 ≤ scaledQueue n A Bp s ℓ' := fun ℓ' =>
      mul_nonneg hr0.le (Nat.cast_nonneg _)
    have hQl : scaledQueue n A Bp s ℓ ≤ lam :=
      (Finset.single_le_sum (fun ℓ' _ => hQnn ℓ') (Finset.mem_univ ℓ)).trans hQtot
    have hQK : queue n A Bp s ℓ ≤ K := by
      have e1 : queue n A Bp s ℓ = q * scaledQueue n A Bp s ℓ := by
        unfold scaledQueue scale; rw [← mul_assoc, ← hr, mul_comm q r, hrq, one_mul]
      rw [e1]
      have : q * scaledQueue n A Bp s ℓ ≤ lam * q := by nlinarith
      have h4 := Nat.lt_floor_add_one (lam * q)
      rw [hK]; push_cast; linarith
    have hwin : ∀ d N : ℕ, d ≤ N → N ≤ ⌊(n : ℝ) * s⌋₊ → N - d ≤ K →
        |Mc A ℓ N - Mc A ℓ d| ≤ 3 * Zmax (Mc A ℓ) K nb := by
      intro d N hdN hN hNK
      have hNN0 : N ≤ N0 := hN.trans (Nat.floor_le_floor
        (mul_le_mul_of_nonneg_left hs.2 hnpos.le))
      exact window (Mc A ℓ) hK1 hdN hNN0 hNK
    have hsnap := snapshot S n A hn hBd0 hd hJ hLip
      hs.1 ℓ (hnonneg s hs.1 ℓ) hQK hwin
    have hscale : scaledQueue n A Bp s ℓ - μ * scaledWorkload n A Bp s ℓ =
        r * (queue n A Bp s ℓ - μ * workload n A Bp s ℓ) := by
      unfold scaledQueue scaledWorkload scale; ring
    rw [hscale, abs_mul, abs_of_pos hr0]
    have hZ6 : 2 * μ * (3 * Zmax (Mc A ℓ) K nb) ≤ ε * q / 2 := by
      have : 6 * μ * x = ε * q / 2 := by rw [hx]; field_simp; ring
      nlinarith
    have hrKB : μ * (r * (K * Bd)) ≤ μ * (lam + 1) * Bd := by
      have : r * (K * Bd) ≤ (lam + 1) * Bd := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hrK hBd0
      nlinarith
    have hfin : |queue n A Bp s ℓ - μ * workload n A Bp s ℓ| ≤ 3 * (ε * q) / 4 := by
      linarith
    calc r * |queue n A Bp s ℓ - μ * workload n A Bp s ℓ| ≤ r * (3 * (ε * q) / 4) :=
          mul_le_mul_of_nonneg_left hfin hr0.le
      _ = 3 * ε / 4 * (r * q) := by ring
      _ = 3 * ε / 4 := by rw [hrq, mul_one]
  have hsup : supNorm (fun s => scaledQueue n A Bp s ℓ - μ * scaledWorkload n A Bp s ℓ) t₀ ≤
      ENNReal.ofReal (3 * ε / 4) := iSup₂_le hbound
  have hlt : ENNReal.ofReal (3 * ε / 4) < ENNReal.ofReal ε :=
    (ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith)
  exact lt_of_le_of_lt hsup hlt

end HighUncertHT.Game.L4

open HighUncertHT.Game HighUncertHT.Game.L4 in
theorem solution {L : ℕ} (S : Setting L) (f : (n : ℕ) → AdversaryControl S n)
    (t₀ : ℝ) (ht₀ : 0 < t₀) (ℓ : Fin L) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => ⨆ β ∈ admissibleStrategies S n,
      (f n).law {ω | ENNReal.ofReal ε ≤ supNorm (fun s =>
        scaledQueue n ((f n).ctrlPath ω) (β ((f n).ctrlPath ω)) s ℓ -
          S.μ ℓ * scaledWorkload n ((f n).ctrlPath ω) (β ((f n).ctrlPath ω)) s ℓ) t₀})
      atTop (𝓝 0) := by
  obtain ⟨c3, hc3⟩ := lemma_3 S
  obtain ⟨c32, hc32⟩ := eq_32 S
  obtain ⟨B0, hB0⟩ := Kn_bounded S
  set Bd := max B0 0 with hBd
  have hBd0 : 0 ≤ Bd := le_max_right _ _
  set μ := S.μ ℓ with hμdef
  have hμ : 0 < μ := S.μ_pos ℓ
  set c3' := max c3 0
  have hc3' : 0 ≤ c3' := le_max_right _ _
  set c' := max c32 0
  have hc' : 0 ≤ c' := le_max_right _ _
  have hc32' : ∀ (n : ℕ) (g : AdversaryControl S n) (ℓ' : Fin L) (s' K' : ℕ),
      ∫⁻ ω, ENNReal.ofReal (((Finset.range (K' + 1)).sup' Finset.nonempty_range_add_one
        (fun m => |∑ i ∈ Finset.Ico s' (s' + m),
          ((g.ctrlPath ω i).2 ℓ' - mean ((g.ctrlPath ω i).1 ℓ'))|)) ^ 4) ∂(g.law)
        ≤ ENNReal.ofReal (c' * ((K' : ℝ) + 1) ^ 2) := fun n g ℓ' s' K' =>
    (hc32 n g ℓ' s' K').trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left c32 0) (by positivity)))
  rw [ENNReal.tendsto_nhds_zero]
  intro e he
  rcases eq_or_ne e ⊤ with rfl | hetop
  · exact Eventually.of_forall fun _ => le_top
  set η := e.toReal with hη
  have hη0 : 0 < η := ENNReal.toReal_pos he.ne' hetop
  have hηe : ENNReal.ofReal η = e := ENNReal.ofReal_toReal hetop
  set lam := 2 * c3' * (t₀ + 1) ^ 2 / η + 1 with hlam
  have hlam1 : 1 ≤ lam := by rw [hlam]; have : 0 ≤ 2 * c3' * (t₀ + 1) ^ 2 / η := by positivity
                             linarith
  have hlam0 : 0 ≤ lam := by linarith
  obtain ⟨R1, hR1⟩ := asymp (c := c') (η := η / 2) hc' ht₀ hlam0 hε hμ (by positivity)
  set R2 := 4 * (μ * (lam + 1) * Bd + 1 + μ * Bd) / ε
  set R := max (max R1 R2) 1
  refine eventually_atTop.2 ⟨⌈R ^ 2⌉₊ + 1, fun n hnN => ?_⟩
  have hn : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set q := Real.sqrt n with hq
  have hq1 : 1 ≤ q := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have hq0 : 0 < q := by linarith
  have hRq : R ≤ q := by
    have h1 : R ^ 2 ≤ n := by
      have := Nat.le_ceil (R ^ 2)
      have : ((⌈R ^ 2⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈R ^ 2⌉₊ ≤ n)
      linarith
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (by positivity)] at h2
    exact h2
  have hR1q : R1 ≤ q := (le_max_left _ _).trans ((le_max_left _ _).trans hRq)
  have hR2q : R2 ≤ q := (le_max_right _ _).trans ((le_max_left _ _).trans hRq)
  have hthr : μ * (lam + 1) * Bd + 1 + μ * Bd ≤ ε * q / 4 := by
    have := hR2q
    rw [div_le_iff₀ hε] at this
    linarith
  set r := (Real.sqrt n)⁻¹ with hr
  have hr0 : 0 < r := inv_pos.2 hq0
  have hrq : r * q = 1 := inv_mul_cancel₀ hq0.ne'
  set K := ⌊lam * q⌋₊ + 1 with hK
  set N0 := ⌊(n : ℝ) * t₀⌋₊ with hN0
  set nb := N0 / K + 1 with hnb
  set x := ε * q / (12 * μ) with hx
  have hx0 : 0 < x := by positivity
  have hK1 : 1 ≤ K := by omega
  have hrK : r * K ≤ lam + 1 := by
    have : (K : ℝ) ≤ lam * q + 1 := by
      rw [hK]; push_cast; linarith [Nat.floor_le (show 0 ≤ lam * q by positivity)]
    have := mul_le_mul_of_nonneg_left this hr0.le
    have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ hq1
    nlinarith
  refine iSup₂_le fun β hβ => ?_
  -- the three events
  set a := fun ω => (f n).ctrlPath ω with ha
  set Nc := {ω | (f n).ctrlPath ω ∉ pathSpace S n} with hNc
  set E1 := {ω | ENNReal.ofReal lam < supNorm (fun s =>
    scaledTotalQueue n ((f n).ctrlPath ω) (β ((f n).ctrlPath ω)) s) t₀} with hE1
  set E2 := ⋃ b ∈ Finset.range (nb + 1), {ω | x ≤ Zb (Mc ((f n).ctrlPath ω) ℓ) K b} with hE2
  have hsub : {ω | ENNReal.ofReal ε ≤ supNorm (fun s =>
        scaledQueue n ((f n).ctrlPath ω) (β ((f n).ctrlPath ω)) s ℓ -
          μ * scaledWorkload n ((f n).ctrlPath ω) (β ((f n).ctrlPath ω)) s ℓ) t₀} ⊆
      Nc ∪ E1 ∪ E2 := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, not_or] at hcon
    obtain ⟨⟨hpath, h1⟩, h2⟩ := hcon
    rw [hNc, Set.mem_setOf_eq, not_not] at hpath
    rw [hE1, Set.mem_setOf_eq, not_lt] at h1
    rw [hE2, Set.mem_iUnion₂] at h2
    push Not at h2
    set A := (f n).ctrlPath ω with hA
    set Bp := β A with hBp
    have hZmax : Zmax (Mc A ℓ) K nb < x := by
      unfold Zmax
      rw [Finset.sup'_lt_iff]
      intro b hb
      have := h2 b hb
      simp only [Set.mem_setOf_eq, not_le] at this
      exact this
    have hadm := hβ
    obtain ⟨_, hLip, hnonneg, _, _⟩ := hadm
    have hd : ∀ i ℓ', |drift ((A i).1 ℓ') (S.μ ℓ') n| ≤ Bd := fun i ℓ' =>
      ((hB0 n ℓ' (drift ((A i).1 ℓ') (S.μ ℓ') n, halfVar ((A i).1 ℓ'))
        ⟨_, (hpath i).1 ℓ', rfl⟩).1).trans (le_max_left _ _)
    have hlt := pathwise S n A hn hBd0 hd (fun i ℓ' => (hpath i).2 ℓ') (hLip A hpath)
      (fun s hs ℓ' => hnonneg A hpath s hs ℓ') hlam0 hε ℓ h1 hZmax hthr
    exact absurd hω (not_le.2 hlt)
  -- measures of the three events
  have hNc0 : (f n).law Nc = 0 := by
    have := ae_ctrlPath_mem_pathSpace S n (f n)
    rw [ae_iff] at this
    exact this
  have hE1 : (f n).law E1 ≤ ENNReal.ofReal (η / 2) := by
    have hmeas : AEMeasurable (fun ω => supNorm (fun s =>
        scaledTotalQueue n ((f n).ctrlPath ω) (β ((f n).ctrlPath ω)) s) t₀) (f n).law := by
      have := aemeasurable_supNorm S n hn (f n) β hβ (fun _ => 1) (fun _ => 0) t₀
      convert this using 3 with ω
      congr 1; funext s
      simp [scaledTotalQueue]
    have hsub1 : E1 ⊆ {ω | ENNReal.ofReal (lam ^ 2) ≤ supNorm (fun s =>
        scaledTotalQueue n ((f n).ctrlPath ω) (β ((f n).ctrlPath ω)) s) t₀ ^ 2} := by
      intro ω hω
      rw [Set.mem_setOf_eq, ENNReal.ofReal_pow hlam0]
      exact pow_le_pow_left₀ (zero_le) hω.le 2
    refine (measure_mono hsub1).trans ((meas_ge_le_lintegral_div (hmeas.pow_const 2)
      (by simp; positivity) ENNReal.ofReal_ne_top).trans ?_)
    have hl3 := ((hc3 n hn t₀ ht₀.le (f n) β hβ).2).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left c3 0) (by positivity)))
    refine (ENNReal.div_le_div_right hl3 _).trans ?_
    rw [← ENNReal.ofReal_div_of_pos (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ (by positivity)]
    have hl2 : lam ≤ lam ^ 2 := le_self_pow₀ hlam1 (by norm_num)
    have h5 : 2 * c3' * (t₀ + 1) ^ 2 ≤ η * lam := by
      rw [hlam, mul_add, mul_div_cancel₀ _ hη0.ne']; linarith
    have h6 : η * lam ≤ η * lam ^ 2 := mul_le_mul_of_nonneg_left hl2 hη0.le
    have h7 : η / 2 * lam ^ 2 = (η * lam ^ 2) / 2 := by ring
    rw [h7]
    linarith only [h5, h6]
  have hE2 : (f n).law E2 ≤ ENNReal.ofReal (η / 2) := by
    refine (E2_bound (f n) hc' (hc32' n) ℓ K nb hx0).trans (ENNReal.ofReal_le_ofReal ?_)
    exact hR1 n hn hR1q
  calc (f n).law {ω | ENNReal.ofReal ε ≤ supNorm (fun s =>
        scaledQueue n ((f n).ctrlPath ω) (β ((f n).ctrlPath ω)) s ℓ -
          μ * scaledWorkload n ((f n).ctrlPath ω) (β ((f n).ctrlPath ω)) s ℓ) t₀}
      ≤ (f n).law (Nc ∪ E1 ∪ E2) := measure_mono hsub
    _ ≤ (f n).law Nc + (f n).law E1 + (f n).law E2 :=
        (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
    _ ≤ 0 + ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := by
        rw [hNc0]; gcongr
    _ = e := by
        rw [zero_add, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves, hηe]

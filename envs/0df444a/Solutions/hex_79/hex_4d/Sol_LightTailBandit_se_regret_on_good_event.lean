-- Prove2me | solution 1 for LightTailBandit.se_regret_on_good_event
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T06:11:24.199588+00:00
-- url     : https://prove2.me/submissions/cb2a8a9e-33cf-466a-969b-d92210873fb6

import Mathlib
import Definitions.hex_19.hex_c3.Def_FoundationsRL_Bandits_pullCount
import Definitions.hex_97.hex_77.Def_LightTailBandit_IsNoiseModel
import Definitions.hex_51.hex_e3.Def_LightTailBandit_reward
import Definitions.hex_f2.hex_2c.Def_LightTailBandit_pseudoRegret
import Definitions.hex_56.hex_01.Def_LightTailBandit_rad
import Definitions.hex_ac.hex_77.Def_LightTailBandit_IsUCBRun
import Definitions.hex_94.hex_1d.Def_LightTailBandit_IsSERun
import Definitions.hex_56.hex_6f.Def_LightTailBandit_goodEvent

open MeasureTheory ProbabilityTheory FoundationsRL.Bandits

namespace LTBAux
open LightTailBandit FoundationsRL.Bandits

lemma pc_succ {K : ℕ} (h : ℕ → Fin K) (t : ℕ) (k : Fin K) :
    pullCount h (t + 1) k = pullCount h t k + if h t = k then 1 else 0 := by
  unfold pullCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with hk
  · first
      | rw [Finset.card_insert_of_notMem (by simp)]
      | rw [Finset.card_insert_of_not_mem (by simp)]
  · simp

lemma pc_mono {K : ℕ} (h : ℕ → Fin K) (k : Fin K) (s t : ℕ) (hst : s ≤ t) :
    pullCount h s k ≤ pullCount h t k := by
  unfold pullCount
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hst))

lemma pc_le {K : ℕ} (h : ℕ → Fin K) (k : Fin K) (t : ℕ) : pullCount h t k ≤ t := by
  unfold pullCount
  calc ((Finset.range t).filter (fun s => h s = k)).card ≤ (Finset.range t).card :=
        Finset.card_filter_le _ _
    _ = t := Finset.card_range t

lemma pc_lt {K : ℕ} (h : ℕ → Fin K) (k : Fin K) (s t : ℕ) (hs : h s = k) (hst : s < t) :
    pullCount h s k < pullCount h t k := by
  have := pc_mono h k (s + 1) t hst
  rw [pc_succ, if_pos hs] at this
  omega

lemma exists_pull {K : ℕ} (h : ℕ → Fin K) (k : Fin K) (m : ℕ) :
    ∀ T', m + 1 ≤ pullCount h T' k → ∃ t < T', h t = k ∧ pullCount h t k = m := by
  intro T'
  induction T' with
  | zero =>
    intro hm
    simp [pullCount] at hm
  | succ T' ih =>
    intro hm
    by_cases h1 : m + 1 ≤ pullCount h T' k
    · obtain ⟨t, ht, r⟩ := ih h1
      exact ⟨t, by omega, r⟩
    · rw [pc_succ] at hm
      by_cases hk : h T' = k
      · rw [if_pos hk] at hm
        exact ⟨T', by omega, hk, by omega⟩
      · rw [if_neg hk] at hm
        omega

lemma armSum_eq {K : ℕ} (T : ℕ) (e : ℕ → Fin K → ℝ) (h : ℕ → Fin K) (k : Fin K) (t : ℕ)
    (ht : t ≤ T) :
    armSum T e h k (pullCount h t k) =
      ∑ s ∈ (Finset.range t).filter (fun s => h s = k), e s k := by
  unfold armSum
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext s
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hsT, hk, hlt⟩
    refine ⟨?_, hk⟩
    by_contra hge
    have := pc_mono h k t s (by omega)
    omega
  · rintro ⟨hst, hk⟩
    exact ⟨by omega, hk, pc_lt h k s t hk hst⟩

lemma empMean_eq {K : ℕ} (θ : Fin K → ℝ) (e : ℕ → Fin K → ℝ) (h : ℕ → Fin K) (t : ℕ)
    (k : Fin K) (hn : pullCount h t k ≠ 0) :
    empMean θ e h t k = θ k +
      (∑ s ∈ (Finset.range t).filter (fun s => h s = k), e s k) / (pullCount h t k : ℝ) := by
  unfold empMean reward
  have hpos : (pullCount h t k : ℝ) ≠ 0 := by exact_mod_cast hn
  have hc : ((Finset.range t).filter (fun s => h s = k)).card = pullCount h t k := rfl
  have hterm : ∀ s ∈ (Finset.range t).filter (fun s => h s = k),
      θ (h s) + e s (h s) = θ k + e s k := fun s hs => by rw [(Finset.mem_filter.mp hs).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hc]
  field_simp

lemma gap_nonneg {K : ℕ} (θ : Fin K → ℝ) (k : Fin K) : 0 ≤ gap θ k := by
  unfold gap θstar
  have := le_ciSup (Finite.bddAbove_range θ) k
  linarith

lemma gap_le {K T : ℕ} (hK : 2 ≤ K) {σ η₁ η₂ : ℝ} (θ : Fin K → ℝ) (e : ℕ → Fin K → ℝ)
    (h : ℕ → Fin K) (hrun : IsUCBRun σ η₁ η₂ T θ e h) (hG : goodEvent σ η₁ η₂ T e h)
    (k : Fin K) (n : ℕ) (hn1 : 1 ≤ n) (hn : n + 1 ≤ pullCount h T k) :
    gap θ k ≤ 2 * rad σ η₁ η₂ T K n := by
  haveI : NeZero K := ⟨by omega⟩
  obtain ⟨b, hb⟩ := exists_eq_ciSup_of_finite (f := θ)
  obtain ⟨t, htT, htk, htn⟩ := exists_pull h k n T hn
  obtain ⟨h1, h2⟩ := hrun t htT
  have hall : ∀ j, pullCount h t j ≠ 0 := by
    intro j hj
    have := h1 ⟨j, hj⟩
    rw [htk] at this
    omega
  have hucb := h2 hall b
  rw [htk] at hucb
  have hbn : 1 ≤ pullCount h t b := Nat.one_le_iff_ne_zero.mpr (hall b)
  have hGb := hG b (pullCount h t b) hbn (le_trans (pc_le h b t) htT.le)
    (pc_mono h b t T htT.le)
  have hGk := hG k (pullCount h t k) (by omega) (le_trans (pc_le h k t) htT.le)
    (pc_mono h k t T htT.le)
  rw [armSum_eq T e h b t htT.le] at hGb
  rw [armSum_eq T e h k t htT.le] at hGk
  rw [empMean_eq θ e h t b (hall b), empMean_eq θ e h t k (hall k)] at hucb
  rw [htn] at hGk hucb
  have hb1 : -((∑ s ∈ (Finset.range t).filter (fun s => h s = b), e s b) /
      (pullCount h t b : ℝ)) ≤
      |∑ s ∈ (Finset.range t).filter (fun s => h s = b), e s b| / (pullCount h t b : ℝ) := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (neg_le_abs _) (Nat.cast_nonneg _)
  have hk1 : (∑ s ∈ (Finset.range t).filter (fun s => h s = k), e s k) / (n : ℝ) ≤
      |∑ s ∈ (Finset.range t).filter (fun s => h s = k), e s k| / (n : ℝ) :=
    div_le_div_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)
  unfold gap θstar
  rw [← hb]
  linarith

lemma n_rad_le {K T : ℕ} (hK : 2 ≤ K) (hT : 3 ≤ T) {σ η₁ η₂ : ℝ} (hσ : 0 < σ)
    (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂) (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * rad σ η₁ η₂ T K n ≤
      σ * (Real.sqrt (Real.log T) * (Real.sqrt η₁ * Real.sqrt T / Real.sqrt K) +
        Real.sqrt (Real.log T) * Real.sqrt η₂ * Real.sqrt n) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hKr : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  have hL : 0 ≤ Real.log T := Real.log_nonneg hT1
  have e1 : Real.sqrt (Real.log T / n) = Real.sqrt (Real.log T) / Real.sqrt (n : ℝ) :=
    Real.sqrt_div hL _
  have h1 : 0 ≤ η₁ * T := mul_nonneg hη₁ (by linarith)
  have h2 : 0 ≤ η₁ * T / K := div_nonneg h1 hKr.le
  have e2 : Real.sqrt (η₁ * T / (n * K)) =
      Real.sqrt η₁ * Real.sqrt T / Real.sqrt K / Real.sqrt (n : ℝ) := by
    rw [show η₁ * T / (n * K) = η₁ * T / K / n by field_simp, Real.sqrt_div h2,
      Real.sqrt_div h1, Real.sqrt_mul hη₁]
  unfold rad
  rw [e1, e2]
  have hsK : Real.sqrt (K : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hKr).ne'
  have haa : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := (Real.mul_self_sqrt hnr.le).symm
  have ha0 : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnr
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Real.sqrt (n : ℝ) := ⟨_, rfl⟩
  rw [← ha] at haa ha0 ⊢
  have hmax : max (Real.sqrt η₁ * Real.sqrt T / Real.sqrt K / a) (Real.sqrt η₂) ≤
      Real.sqrt η₁ * Real.sqrt T / Real.sqrt K / a + Real.sqrt η₂ :=
    max_le (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (le_add_of_nonneg_left (by positivity))
  calc (n : ℝ) * (σ * (Real.sqrt (Real.log T) / a) *
        max (Real.sqrt η₁ * Real.sqrt T / Real.sqrt K / a) (Real.sqrt η₂))
      ≤ (n : ℝ) * (σ * (Real.sqrt (Real.log T) / a) *
        (Real.sqrt η₁ * Real.sqrt T / Real.sqrt K / a + Real.sqrt η₂)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmax (by positivity)) hnr.le
    _ = σ * (Real.sqrt (Real.log T) * (Real.sqrt η₁ * Real.sqrt T / Real.sqrt K) +
        Real.sqrt (Real.log T) * Real.sqrt η₂ * a) := by
        rw [haa]
        field_simp

section SE
variable {K : ℕ} (σ η₁ η₂ : ℝ) (T : ℕ) (θ : Fin K → ℝ) (e : ℕ → Fin K → ℝ) (h : ℕ → Fin K)

lemma start_succ (m : ℕ) : start σ η₁ η₂ T θ e h (m + 1) = start σ η₁ η₂ T θ e h m + (active σ η₁ η₂ T θ e h m).card := rfl

lemma active_succ (m : ℕ) (k : Fin K) : k ∈ active σ η₁ η₂ T θ e h (m + 1) ↔ k ∈ active σ η₁ η₂ T θ e h m ∧
    ¬ ∃ k' ∈ active σ η₁ η₂ T θ e h m, phaseMean θ e h (start σ η₁ η₂ T θ e h (m + 1)) (m + 1) k' - rad σ η₁ η₂ T K (m + 1) >
      phaseMean θ e h (start σ η₁ η₂ T θ e h (m + 1)) (m + 1) k + rad σ η₁ η₂ T K (m + 1) := by
  unfold active start
  simp only [seState, Finset.mem_filter]

lemma pc_split (j : Fin K) (a b : ℕ) (hab : a ≤ b) :
    pullCount h b j = pullCount h a j + ((Finset.Ico a b).filter (fun u => h u = j)).card := by
  unfold pullCount
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
  exact (Finset.sum_range_add_sum_Ico _ hab).symm

lemma window (hrun : IsSERun σ η₁ η₂ T θ e h) (m : ℕ) (hm : start σ η₁ η₂ T θ e h (m + 1) ≤ T) (j : Fin K)
    (hj : j ∈ active σ η₁ η₂ T θ e h m) :
    ((Finset.Ico (start σ η₁ η₂ T θ e h m) (start σ η₁ η₂ T θ e h (m + 1))).filter (fun u => h u = j)).card = 1 := by
  classical
  have hinj : Set.InjOn h (Finset.Ico (start σ η₁ η₂ T θ e h m) (start σ η₁ η₂ T θ e h (m + 1)) : Set ℕ) := by
    intro u hu v hv huv
    simp only [Finset.coe_Ico, Set.mem_Ico] at hu hv
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact (hrun m v hv.1 hv.2 (by omega)).2 u hu.1 hlt huv
    · exact (hrun m u hu.1 hu.2 (by omega)).2 v hv.1 hlt huv.symm
  have himg : (Finset.Ico (start σ η₁ η₂ T θ e h m) (start σ η₁ η₂ T θ e h (m + 1))).image h = active σ η₁ η₂ T θ e h m := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_Ico] at hu
      exact (hrun m u hu.1 hu.2 (by omega)).1
    · rw [Finset.card_image_of_injOn hinj, Nat.card_Ico, start_succ]
      omega
  have hj' : j ∈ (Finset.Ico (start σ η₁ η₂ T θ e h m) (start σ η₁ η₂ T θ e h (m + 1))).image h := by
    rw [himg]
    exact hj
  obtain ⟨u, hu, huj⟩ := Finset.mem_image.mp hj'
  rw [Finset.card_eq_one]
  refine ⟨u, ?_⟩
  ext v
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hv, hvj⟩
    exact hinj (by simpa using hv) (by simpa using hu) (hvj.trans huj.symm)
  · rintro rfl
    exact ⟨hu, huj⟩

lemma pc_start (hrun : IsSERun σ η₁ η₂ T θ e h) :
    ∀ m, start σ η₁ η₂ T θ e h m ≤ T → ∀ j ∈ active σ η₁ η₂ T θ e h m, pullCount h (start σ η₁ η₂ T θ e h m) j = m := by
  intro m
  induction m with
  | zero =>
    intro _ j _
    simp [start, seState, pullCount]
  | succ m ih =>
    intro hm j hj
    have hle : start σ η₁ η₂ T θ e h m ≤ start σ η₁ η₂ T θ e h (m + 1) := by
      rw [start_succ]
      omega
    have hjm := ((active_succ σ η₁ η₂ T θ e h m j).mp hj).1
    rw [pc_split h j _ _ hle, ih (by omega) j hjm, window σ η₁ η₂ T θ e h hrun m hm j hjm]

lemma pc_next (hrun : IsSERun σ η₁ η₂ T θ e h) (m : ℕ) (hm : start σ η₁ η₂ T θ e h (m + 1) ≤ T) (j : Fin K)
    (hj : j ∈ active σ η₁ η₂ T θ e h m) : pullCount h (start σ η₁ η₂ T θ e h (m + 1)) j = m + 1 := by
  have hle : start σ η₁ η₂ T θ e h m ≤ start σ η₁ η₂ T θ e h (m + 1) := by
    rw [start_succ]
    omega
  rw [pc_split h j _ _ hle, pc_start σ η₁ η₂ T θ e h hrun m (by omega) j hj,
    window σ η₁ η₂ T θ e h hrun m hm j hj]

lemma phaseMean_bound (hrun : IsSERun σ η₁ η₂ T θ e h) (hG : goodEvent σ η₁ η₂ T e h) (m : ℕ)
    (hm : start σ η₁ η₂ T θ e h (m + 1) ≤ T) (j : Fin K) (hj : j ∈ active σ η₁ η₂ T θ e h m) :
    |phaseMean θ e h (start σ η₁ η₂ T θ e h (m + 1)) (m + 1) j - θ j| ≤ rad σ η₁ η₂ T K (m + 1) := by
  have hpc := pc_next σ η₁ η₂ T θ e h hrun m hm j hj
  have hemp := empMean_eq θ e h (start σ η₁ η₂ T θ e h (m + 1)) j (by omega)
  have harm := armSum_eq T e h j (start σ η₁ η₂ T θ e h (m + 1)) hm
  have hpm : phaseMean θ e h (start σ η₁ η₂ T θ e h (m + 1)) (m + 1) j = empMean θ e h (start σ η₁ η₂ T θ e h (m + 1)) j := by
    unfold phaseMean empMean
    rw [hpc]
  rw [hpc] at hemp harm
  have hg := hG j (m + 1) (by omega) (by have := pc_le h j (start σ η₁ η₂ T θ e h (m + 1)); omega)
    (by have := pc_mono h j _ T hm; omega)
  rw [hpm, hemp, ← harm, add_sub_cancel_left, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))]
  exact hg

lemma best_active (hrun : IsSERun σ η₁ η₂ T θ e h) (hG : goodEvent σ η₁ η₂ T e h) (b : Fin K)
    (hb : ∀ j, θ j ≤ θ b) : ∀ m, start σ η₁ η₂ T θ e h m ≤ T → b ∈ active σ η₁ η₂ T θ e h m := by
  intro m
  induction m with
  | zero =>
    intro _
    simp [active, seState]
  | succ m ih =>
    intro hm
    have hle : start σ η₁ η₂ T θ e h m ≤ start σ η₁ η₂ T θ e h (m + 1) := by
      rw [start_succ]
      omega
    have hbm := ih (by omega)
    rw [active_succ]
    refine ⟨hbm, ?_⟩
    rintro ⟨k', hk', hgt⟩
    have h1 := abs_le.mp (phaseMean_bound σ η₁ η₂ T θ e h hrun hG m hm k' hk')
    have h2 := abs_le.mp (phaseMean_bound σ η₁ η₂ T θ e h hrun hG m hm b hbm)
    have := hb k'
    linarith [h1.2, h2.1]

lemma start_ge (hne : ∀ m, start σ η₁ η₂ T θ e h m ≤ T → (active σ η₁ η₂ T θ e h m).Nonempty) : ∀ m, m ≤ start σ η₁ η₂ T θ e h m ∨ T < start σ η₁ η₂ T θ e h m := by
  intro m
  induction m with
  | zero =>
    left
    exact Nat.zero_le _
  | succ m ih =>
    rw [start_succ]
    by_cases hT : start σ η₁ η₂ T θ e h m ≤ T
    · have := Finset.card_pos.mpr (hne m hT)
      rcases ih with h1 | h1
      · left
        omega
      · omega
    · right
      omega

lemma exists_phase (hne : ∀ m, start σ η₁ η₂ T θ e h m ≤ T → (active σ η₁ η₂ T θ e h m).Nonempty) (t : ℕ) (ht : t < T) :
    ∃ m, start σ η₁ η₂ T θ e h m ≤ t ∧ t < start σ η₁ η₂ T θ e h (m + 1) := by
  classical
  have hex : ∃ m, t < start σ η₁ η₂ T θ e h (m + 1) :=
    ⟨t, by rcases start_ge σ η₁ η₂ T θ e h hne (t + 1) with h1 | h1 <;> omega⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  by_cases h0 : Nat.find hex = 0
  · rw [h0]
    simp [start, seState]
  · obtain ⟨m', hm'⟩ : ∃ m', Nat.find hex = m' + 1 := ⟨Nat.find hex - 1, by omega⟩
    have := Nat.find_min hex (m := m') (by omega)
    rw [hm']
    omega

lemma se_gap_le (hK : 2 ≤ K) (hrun : IsSERun σ η₁ η₂ T θ e h) (hG : goodEvent σ η₁ η₂ T e h)
    (k : Fin K) (n : ℕ) (hn1 : 1 ≤ n) (hn : n + 1 ≤ pullCount h T k) :
    gap θ k ≤ 4 * rad σ η₁ η₂ T K n := by
  haveI : NeZero K := ⟨by omega⟩
  obtain ⟨b, hb⟩ := exists_eq_ciSup_of_finite (f := θ)
  have hbmax : ∀ j, θ j ≤ θ b := fun j => by
    rw [hb]
    exact le_ciSup (Finite.bddAbove_range θ) j
  have hbA := best_active σ η₁ η₂ T θ e h hrun hG b hbmax
  obtain ⟨t, htT, htk, htn⟩ := exists_pull h k n T hn
  obtain ⟨m, hm1, hm2⟩ := exists_phase σ η₁ η₂ T θ e h (fun m hm => ⟨b, hbA m hm⟩) t htT
  obtain ⟨hkA, hdist⟩ := hrun m t hm1 hm2 htT
  rw [htk] at hkA hdist
  have hzero : ((Finset.Ico (start σ η₁ η₂ T θ e h m) t).filter (fun u => h u = k)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u hu
    rw [Finset.mem_Ico] at hu
    exact hdist u hu.1 hu.2
  have hpc := pc_split h k _ _ hm1
  rw [hzero, pc_start σ η₁ η₂ T θ e h hrun m (by omega) k hkA, htn] at hpc
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hsT : start σ η₁ η₂ T θ e h (m' + 1) ≤ T := by omega
  obtain ⟨hkA', hnd⟩ := (active_succ σ η₁ η₂ T θ e h m' k).mp hkA
  have hle : start σ η₁ η₂ T θ e h m' ≤ start σ η₁ η₂ T θ e h (m' + 1) := by
    rw [start_succ]
    omega
  have hbm := hbA m' (by omega)
  have h1 := abs_le.mp (phaseMean_bound σ η₁ η₂ T θ e h hrun hG m' hsT b hbm)
  have h2 := abs_le.mp (phaseMean_bound σ η₁ η₂ T θ e h hrun hG m' hsT k hkA')
  have h3 : phaseMean θ e h (start σ η₁ η₂ T θ e h (m' + 1)) (m' + 1) b - rad σ η₁ η₂ T K (m' + 1) ≤
      phaseMean θ e h (start σ η₁ η₂ T θ e h (m' + 1)) (m' + 1) k + rad σ η₁ η₂ T K (m' + 1) := by
    by_contra hc
    push_neg at hc
    exact hnd ⟨b, hbm, hc⟩
  have hnm : n = m' + 1 := by omega
  rw [hnm]
  unfold gap θstar
  rw [← hb]
  linarith [h1.1, h2.2]

end SE

end LTBAux

open LightTailBandit

theorem solution {K T : ℕ} (hK : 2 ≤ K) (hT : 3 ≤ T) (hKT : K ≤ T)
    {σ η₁ η₂ : ℝ} (hσ : 0 < σ) (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂)
    (θ : Fin K → ℝ) (hgap : ∀ k, gap θ k ≤ 1)
    (e : ℕ → Fin K → ℝ) (h : ℕ → Fin K)
    (hrun : IsSERun σ η₁ η₂ T θ e h) (hG : goodEvent σ η₁ η₂ T e h) :
    pseudoRegret θ T h ≤ 2 * K + 8 * σ * Real.sqrt (max η₁ η₂ * K * T * Real.log T) := by
  classical
  have hKr : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  have hL : 0 ≤ Real.log T := Real.log_nonneg hT1
  have harm : ∀ k, (pullCount h T k : ℝ) * gap θ k ≤
      1 + 4 * σ * (Real.sqrt (Real.log T) * (Real.sqrt η₁ * Real.sqrt T / Real.sqrt K)) +
        4 * σ * (Real.sqrt (Real.log T) * Real.sqrt η₂) * Real.sqrt (pullCount h T k : ℝ) := by
    intro k
    have hg0 : 0 ≤ gap θ k := LTBAux.gap_nonneg θ k
    have hg1 := hgap k
    have hA : 0 ≤ 4 * σ * (Real.sqrt (Real.log T) *
        (Real.sqrt η₁ * Real.sqrt T / Real.sqrt K)) := by positivity
    by_cases hN : pullCount h T k ≤ 1
    · have hN' : (pullCount h T k : ℝ) ≤ 1 := by exact_mod_cast hN
      have hB : 0 ≤ 4 * σ * (Real.sqrt (Real.log T) * Real.sqrt η₂) *
          Real.sqrt (pullCount h T k : ℝ) := by positivity
      have := mul_le_mul hN' hg1 hg0 zero_le_one
      linarith
    · obtain ⟨n, hn⟩ : ∃ n, pullCount h T k = n + 1 := ⟨pullCount h T k - 1, by omega⟩
      have hn1 : 1 ≤ n := by omega
      have hgl := LTBAux.se_gap_le σ η₁ η₂ T θ e h hK hrun hG k n hn1 (by omega)
      have hr := LTBAux.n_rad_le hK hT hσ hη₁ hη₂ n hn1
      rw [hn]
      push_cast
      have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hsq : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
      have h1 : (n : ℝ) * gap θ k ≤ n * (4 * rad σ η₁ η₂ T K n) :=
        mul_le_mul_of_nonneg_left hgl hnn
      have h2 : 4 * σ * (Real.sqrt (Real.log T) * Real.sqrt η₂) * Real.sqrt (n : ℝ) ≤
          4 * σ * (Real.sqrt (Real.log T) * Real.sqrt η₂) * Real.sqrt ((n : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      linarith
  have hsumN : ∑ k, pullCount h T k = T := by
    have := Finset.card_eq_sum_card_fiberwise (s := Finset.range T) (t := Finset.univ) (f := h)
      (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_range] at this
    exact this.symm
  have hsumR : ∑ k, (pullCount h T k : ℝ) = T := by exact_mod_cast hsumN
  have hCS : ∑ k, Real.sqrt (pullCount h T k : ℝ) ≤ Real.sqrt K * Real.sqrt T := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin K => (1 : ℝ))
      (fun k => Real.sqrt (pullCount h T k : ℝ))
    have hsq : ∀ k : Fin K, Real.sqrt (pullCount h T k : ℝ) ^ 2 = (pullCount h T k : ℝ) :=
      fun k => Real.sq_sqrt (Nat.cast_nonneg _)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hsq, hsumR] at h1
    have h0 : 0 ≤ ∑ k, Real.sqrt (pullCount h T k : ℝ) :=
      Finset.sum_nonneg (fun k _ => Real.sqrt_nonneg _)
    rw [← Real.sqrt_mul (Nat.cast_nonneg K), ← Real.sqrt_sq h0]
    exact Real.sqrt_le_sqrt h1
  have hM0 : 0 ≤ max η₁ η₂ := le_trans hη₁ (le_max_left _ _)
  have F3 : Real.sqrt (max η₁ η₂ * K * T * Real.log T) =
      Real.sqrt (max η₁ η₂) * Real.sqrt K * Real.sqrt T * Real.sqrt (Real.log T) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul hM0]
  have hs1 : Real.sqrt η₁ ≤ Real.sqrt (max η₁ η₂) := Real.sqrt_le_sqrt (le_max_left _ _)
  have hs2 : Real.sqrt η₂ ≤ Real.sqrt (max η₁ η₂) := Real.sqrt_le_sqrt (le_max_right _ _)
  have hsK0 : Real.sqrt (K : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hKr).ne'
  have hdiv : (K : ℝ) / Real.sqrt K = Real.sqrt K := by
    rw [div_eq_iff hsK0]
    exact (Real.mul_self_sqrt hKr.le).symm
  have F1 : (K : ℝ) * (4 * σ * (Real.sqrt (Real.log T) *
      (Real.sqrt η₁ * Real.sqrt T / Real.sqrt K))) =
      4 * σ * (Real.sqrt (Real.log T) * Real.sqrt K * Real.sqrt T) * Real.sqrt η₁ := by
    calc (K : ℝ) * (4 * σ * (Real.sqrt (Real.log T) *
          (Real.sqrt η₁ * Real.sqrt T / Real.sqrt K)))
        = 4 * σ * (Real.sqrt (Real.log T) * Real.sqrt η₁ * Real.sqrt T) *
          ((K : ℝ) / Real.sqrt K) := by ring
      _ = 4 * σ * (Real.sqrt (Real.log T) * Real.sqrt K * Real.sqrt T) * Real.sqrt η₁ := by
          rw [hdiv]
          ring
  have t2 := mul_le_mul_of_nonneg_left hCS
    (by positivity : 0 ≤ 4 * σ * (Real.sqrt (Real.log T) * Real.sqrt η₂))
  have hc : 0 ≤ 4 * σ * (Real.sqrt (Real.log T) * Real.sqrt K * Real.sqrt T) := by positivity
  have t3 := mul_le_mul_of_nonneg_left hs1 hc
  have t4 := mul_le_mul_of_nonneg_left hs2 hc
  unfold pseudoRegret
  calc ∑ k, (pullCount h T k : ℝ) * gap θ k
      ≤ ∑ k : Fin K, (1 + 4 * σ * (Real.sqrt (Real.log T) *
          (Real.sqrt η₁ * Real.sqrt T / Real.sqrt K)) +
        4 * σ * (Real.sqrt (Real.log T) * Real.sqrt η₂) * Real.sqrt (pullCount h T k : ℝ)) :=
        Finset.sum_le_sum (fun k _ => harm k)
    _ = (K : ℝ) + K * (4 * σ * (Real.sqrt (Real.log T) *
          (Real.sqrt η₁ * Real.sqrt T / Real.sqrt K))) +
        4 * σ * (Real.sqrt (Real.log T) * Real.sqrt η₂) *
          ∑ k, Real.sqrt (pullCount h T k : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, mul_one,
          ← Finset.mul_sum]
    _ ≤ 2 * K + 8 * σ * Real.sqrt (max η₁ η₂ * K * T * Real.log T) := by
        rw [F3, F1]
        linarith

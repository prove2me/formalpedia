-- Prove2me | solution 1 for ExplainInfoDesign.bipooling_unif_two_thirds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:03:07.975777+00:00
-- url     : https://prove2.me/submissions/1952df02-4856-4978-9a69-db0ccae30097

import Mathlib
import Definitions.hex_62.hex_88.Def_ExplainInfoDesign_BiPooling
import Definitions.hex_22.hex_66.Def_ExplainInfoDesign_IntervalPartitional
import Theorems.hex_9b.hex_ea.Thm_ExplainInfoDesign_lemma_3_1
open MeasureTheory Set

namespace T23BP

open ExplainInfoDesign

theorem sig_le_one {K : ℕ} (π : Scheme ℝ K) (s : Fin K) (θ : ℝ) : π.sig s θ ≤ 1 := by
  rw [← π.sum_sig θ]; exact Finset.single_le_sum (fun i _ => π.sig_nonneg i θ) (Finset.mem_univ s)

theorem other_zero {m : ℕ} (ρ : Scheme ℝ m) (j k : Fin m) (hjk : j ≠ k) (θ : ℝ)
    (h : ρ.sig k θ = 1) : ρ.sig j θ = 0 := by
  have hs := ρ.sum_sig θ
  have : ∑ s ∈ ({k, j} : Finset (Fin m)), ρ.sig s θ ≤ ∑ s, ρ.sig s θ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => ρ.sig_nonneg i θ)
  rw [Finset.sum_pair (Ne.symm hjk), hs, h] at this
  linarith [ρ.sig_nonneg j θ]

theorem intInt_sig {m : ℕ} (ρ : Scheme ℝ m) (j : Fin m) (f : ℝ → ℝ) (hf : Continuous f) (l r : ℝ) :
    IntervalIntegrable (fun θ => ρ.sig j θ * f θ) volume l r := by
  apply IntervalIntegrable.mul_continuousOn _ hf.continuousOn
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := 1) ?_ (ρ.measurable_sig j).aestronglyMeasurable ?_
  · simp
  · exact Filter.Eventually.of_forall fun θ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (ρ.sig_nonneg j θ)]; exact sig_le_one ρ j θ

theorem cell_int {m : ℕ} (ρ : Scheme ℝ m) (c : ℕ → ℝ) (hc : ∀ i < m, c i ≤ c (i + 1))
    (hcell : ∀ i : Fin m, ∀ θ ∈ Ioo (c i) (c (i + 1)), ρ.sig i θ = 1) (j : Fin m) (f : ℝ → ℝ)
    (hf : Continuous f) :
    ∫ θ in c 0..c m, ρ.sig j θ * f θ = ∫ θ in c j..c (j + 1), f θ := by
  rw [← intervalIntegral.sum_integral_adjacent_intervals (fun k _ => intInt_sig ρ j f hf _ _)]
  have hterm : ∀ k ∈ Finset.range m, ∫ θ in c k..c (k + 1), ρ.sig j θ * f θ =
      if k = (j : ℕ) then ∫ θ in c j..c (j + 1), f θ else 0 := by
    intro k hk
    have hk' : k < m := Finset.mem_range.mp hk
    have hae : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (c k) (c (k + 1)) →
        ρ.sig j θ * f θ = (if k = (j : ℕ) then f θ else 0) := by
      filter_upwards [volume.ae_ne (c (k + 1))] with θ hne hθ
      rw [uIoc_of_le (hc k hk')] at hθ
      have hθ' : θ ∈ Ioo (c (⟨k, hk'⟩ : Fin m)) (c ((⟨k, hk'⟩ : Fin m) + 1)) :=
        ⟨hθ.1, lt_of_le_of_ne hθ.2 hne⟩
      have h1 := hcell ⟨k, hk'⟩ θ hθ'
      split_ifs with hkj
      · have : j = ⟨k, hk'⟩ := Fin.ext hkj.symm
        rw [this, h1, one_mul]
      · have : j ≠ ⟨k, hk'⟩ := fun h => hkj (by rw [h])
        rw [other_zero ρ j ⟨k, hk'⟩ this θ h1, zero_mul]
    rw [intervalIntegral.integral_congr_ae hae]
    split_ifs with hkj
    · subst hkj; rfl
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range m) (j : ℕ)]
  simp [j.isLt]

theorem term_alg (ℓ l r : ℝ) (hℓ : 0 < ℓ) (hlr : l ≤ r) (u : ℝ → ℝ) :
    ℓ⁻¹ * (r - l) * u ((ℓ⁻¹ * (r - l))⁻¹ * (ℓ⁻¹ * ((r ^ 2 - l ^ 2) / 2))) =
      ℓ⁻¹ * ((r - l) * u ((l + r) / 2)) := by
  rcases eq_or_lt_of_le hlr with h | h
  · subst h; simp
  · have hrl : r - l ≠ 0 := by linarith
    have harg : (ℓ⁻¹ * (r - l))⁻¹ * (ℓ⁻¹ * ((r ^ 2 - l ^ 2) / 2)) = (l + r) / 2 := by
      field_simp; ring
    rw [harg]; ring

theorem integral_nu (b b' : ℝ) (h : b < b') (f : ℝ → ℝ) :
    ∫ θ, f θ ∂((ENNReal.ofReal (b' - b))⁻¹ • volume.restrict (Icc b b')) =
      (b' - b)⁻¹ * ∫ θ in Icc b b', f θ := by
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]

theorem part_value {m : ℕ} (lo hi : ℝ) (hlh : lo < hi) (ρ : Scheme ℝ m) (c : ℕ → ℝ)
    (hc0 : c 0 = lo) (hcm : c m = hi) (hc : ∀ i < m, c i ≤ c (i + 1))
    (hcell : ∀ i : Fin m, ∀ θ ∈ Ioo (c i) (c (i + 1)), ρ.sig i θ = 1) (u : ℝ → ℝ) :
    expUtil ((ENNReal.ofReal (hi - lo))⁻¹ • volume.restrict (Icc lo hi)) u ρ =
      (hi - lo)⁻¹ * ∑ j ∈ Finset.range m, (c (j + 1) - c j) * u ((c j + c (j + 1)) / 2) := by
  have hI : ∀ (f : ℝ → ℝ), Continuous f → ∀ j : Fin m,
      ∫ θ in Icc lo hi, ρ.sig j θ * f θ = ∫ θ in c j..c (j + 1), f θ := by
    intro f hf j
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlh.le, ← hc0, ← hcm]
    exact cell_int ρ c hc hcell j f hf
  simp only [expUtil, sigProb, postMean, smul_eq_mul, integral_nu lo hi hlh]
  rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun j => (hi - lo)⁻¹ *
    ((c (j + 1) - c j) * u ((c j + c (j + 1)) / 2)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := hI (fun _ => 1) continuous_const j
  have h2 := hI (fun θ => θ) continuous_id j
  simp only [mul_one] at h1
  rw [h1, h2, intervalIntegral.integral_const, integral_id, smul_eq_mul, mul_one]
  have hj := hc j j.isLt
  rw [← term_alg (hi - lo) (c j) (c (j + 1)) (by linarith) hj u]

noncomputable def HH (K' : ℕ) (a : ℕ → ℝ) (j : ℕ) (θ : ℝ) : ℝ :=
  if j = 0 then 1 else if K' ≤ j then 0 else if a j ≤ θ then 1 else 0

theorem HH_meas (K' : ℕ) (a : ℕ → ℝ) (j : ℕ) : Measurable (HH K' a j) := by
  unfold HH
  by_cases h0 : j = 0
  · simp only [h0, if_true]; exact measurable_const
  · by_cases h1 : K' ≤ j
    · simp only [h0, h1, if_true, if_false]; exact measurable_const
    · simp only [h0, h1, if_false]
      exact Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
        measurable_const

theorem HH_anti (K' : ℕ) (a : ℕ → ℝ) (hmono : ∀ i < K', a i ≤ a (i + 1)) (j : ℕ) (θ : ℝ) :
    HH K' a (j + 1) θ ≤ HH K' a j θ := by
  unfold HH
  by_cases h0 : j = 0
  · simp only [h0, if_true]; split_ifs <;> norm_num
  · simp only [h0, if_false, Nat.add_one_ne_zero]
    by_cases h1 : K' ≤ j
    · have : K' ≤ j + 1 := by omega
      simp [h1, this]
    · simp only [h1, if_false]
      have hm := hmono j (by omega)
      split_ifs with h2 h3 h4 <;> (try norm_num) <;>
        exact absurd (le_trans hm ‹a (j + 1) ≤ θ›) ‹¬a j ≤ θ›

noncomputable def partScheme (K' : ℕ) (hK : 0 < K') (a : ℕ → ℝ)
    (hmono : ∀ i < K', a i ≤ a (i + 1)) : Scheme ℝ K' where
  sig := fun j θ => HH K' a j θ - HH K' a (j + 1) θ
  measurable_sig := fun j => (HH_meas K' a j).sub (HH_meas K' a (j + 1))
  sig_nonneg := fun j θ => by have := HH_anti K' a hmono j θ; linarith
  sum_sig := fun θ => by
    rw [Fin.sum_univ_eq_sum_range (fun j => HH K' a j θ - HH K' a (j + 1) θ),
      Finset.sum_range_sub']
    simp [HH, hK.ne']

theorem part_exists (u : ℝ → ℝ) (K' : ℕ) (hK : 0 < K') (a : ℕ → ℝ) (ha0 : a 0 = 0) (haK : a K' = 1)
    (hmono : ∀ i < K', a i ≤ a (i + 1)) :
    ∃ πA : Scheme ℝ K', IsIntervalPartitional K' πA ∧
      expUtil unifUnit u πA = ∑ j ∈ Finset.range K', (a (j + 1) - a j) * u ((a j + a (j + 1)) / 2) := by
  have hcell : ∀ i : Fin K', ∀ θ ∈ Ioo (a i) (a (i + 1)), (partScheme K' hK a hmono).sig i θ = 1 := by
    intro i θ hθ
    simp only [partScheme, HH]
    have h1 : (if (i : ℕ) = 0 then (1:ℝ) else if K' ≤ (i : ℕ) then 0 else if a i ≤ θ then 1 else 0)
        = 1 := by
      split_ifs with h0 h1 h2
      · rfl
      · exact absurd i.isLt (by omega)
      · rfl
      · exact absurd hθ.1.le h2
    have h2 : (if (i : ℕ) + 1 = 0 then (1:ℝ) else if K' ≤ (i : ℕ) + 1 then 0 else
        if a ((i : ℕ) + 1) ≤ θ then 1 else 0) = 0 := by
      simp only [Nat.add_one_ne_zero, if_false]
      split_ifs with h1 h2
      · rfl
      · exact absurd h2 (not_le.mpr hθ.2)
      · rfl
    rw [h1, h2]; norm_num
  refine ⟨partScheme K' hK a hmono, ⟨a, ha0, haK, hmono, hcell⟩, ?_⟩
  have := part_value 0 1 one_pos (partScheme K' hK a hmono) a ha0 haK hmono hcell u
  have e : ((ENNReal.ofReal (1 - 0))⁻¹ • volume.restrict (Icc (0:ℝ) 1)) = unifUnit := by
    simp [unifUnit]
  rw [e] at this; rw [this]; simp

def NN (k : ℕ → ℕ) (i : ℕ) : ℕ := ∑ l ∈ Finset.range i, k l

noncomputable def AA (k : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (b0 : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ => b0
  | i + 1 => fun j => if j ≤ NN k i then AA k c b0 i j else c i (j - NN k i)

theorem concat (b : ℕ → ℝ) (n : ℕ) (k : ℕ → ℕ) (c : ℕ → ℕ → ℝ)
    (hc0 : ∀ i < n, c i 0 = b i) (hck : ∀ i < n, c i (k i) = b (i + 1))
    (hmono : ∀ i < n, ∀ j < k i, c i j ≤ c i (j + 1)) (g : ℝ → ℝ → ℝ) :
    ∀ i ≤ n, AA k c (b 0) i 0 = b 0 ∧ AA k c (b 0) i (NN k i) = b i ∧
      (∀ j < NN k i, AA k c (b 0) i j ≤ AA k c (b 0) i (j + 1)) ∧
      ∑ j ∈ Finset.range (NN k i), g (AA k c (b 0) i j) (AA k c (b 0) i (j + 1)) =
        ∑ l ∈ Finset.range i, ∑ j ∈ Finset.range (k l), g (c l j) (c l (j + 1)) := by
  intro i
  induction i with
  | zero => intro _; simp [AA, NN]
  | succ i ih =>
    intro hi
    obtain ⟨h0, hN, hm, hs⟩ := ih (by omega)
    have hNs : NN k (i + 1) = NN k i + k i := by simp [NN, Finset.sum_range_succ]
    have hlow : ∀ j, j ≤ NN k i → AA k c (b 0) (i + 1) j = AA k c (b 0) i j := by
      intro j hj; simp [AA, hj]
    have hkey : ∀ j, NN k i ≤ j → AA k c (b 0) (i + 1) j = c i (j - NN k i) := by
      intro j hj
      by_cases hj' : j ≤ NN k i
      · have : j = NN k i := le_antisymm hj' hj
        rw [hlow j hj', this, hN, Nat.sub_self, hc0 i (by omega)]
      · simp [AA, hj']
    refine ⟨by rw [hlow 0 (Nat.zero_le _), h0], ?_, ?_, ?_⟩
    · rw [hNs, hkey _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hck i (by omega)]
    · intro j hj
      rw [hNs] at hj
      by_cases hj1 : j + 1 ≤ NN k i
      · rw [hlow j (by omega), hlow (j + 1) hj1]; exact hm j (by omega)
      · rw [hkey j (by omega), hkey (j + 1) (by omega),
          show j + 1 - NN k i = (j - NN k i) + 1 by omega]
        exact hmono i (by omega) _ (by omega)
    · rw [hNs, Finset.sum_range_add, Finset.sum_range_succ, ← hs]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        have := Finset.mem_range.mp hj
        rw [hlow j (by omega), hlow (j + 1) (by omega)]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [hkey _ (Nat.le_add_right _ _), hkey _ (by omega), Nat.add_sub_cancel_left,
          show NN k i + j + 1 - NN k i = j + 1 by omega]

noncomputable def two {K : ℕ} (π : Scheme ℝ K) (s1 : Fin K) : Scheme ℝ 2 where
  sig := fun j θ => if j = 0 then π.sig s1 θ else 1 - π.sig s1 θ
  measurable_sig := fun j => by
    by_cases h : j = 0
    · simp only [h, if_true]; exact π.measurable_sig s1
    · simp only [h, if_false]; exact measurable_const.sub (π.measurable_sig s1)
  sig_nonneg := fun j θ => by
    split_ifs
    · exact π.sig_nonneg s1 θ
    · linarith [sig_le_one π s1 θ]
  sum_sig := fun θ => by simp [Fin.sum_univ_two]

theorem intOn_sig {K : ℕ} (π : Scheme ℝ K) (s : Fin K) (l r : ℝ) :
    IntegrableOn (π.sig s) (Icc l r) := by
  refine Measure.integrableOn_of_bounded (M := 1) ?_ (π.measurable_sig s).aestronglyMeasurable ?_
  · simp
  · exact Filter.Eventually.of_forall fun θ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (π.sig_nonneg s θ)]; exact sig_le_one π s θ

theorem per (u : ℝ → ℝ) (hu : IsUtility stateInterval u) {K n : ℕ} (π : Scheme ℝ K) (b : ℕ → ℝ)
    (part : Fin K → Fin n) (hπ : IsBiPoolingWith unifUnit π n b part) (i : ℕ) (hi : i < n) :
    ∃ k : ℕ, ∃ c : ℕ → ℝ, c 0 = b i ∧ c k = b (i + 1) ∧ (∀ j < k, c j ≤ c (j + 1)) ∧
      2 * k ≤ 3 * (Finset.univ.filter
        (fun s => (part s : ℕ) = i ∧ 0 < sigProb unifUnit π s)).card ∧
      2 / 3 * ∑ s ∈ Finset.univ.filter (fun s => (part s : ℕ) = i),
          sigProb unifUnit π s * u (postMean unifUnit π s) ≤
        ∑ j ∈ Finset.range k, (c (j + 1) - c j) * u ((c j + c (j + 1)) / 2) := by
  obtain ⟨hb0, hbn, hbm, hsupp, hcard⟩ := hπ
  have hu0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ u x := fun x hx => (hu.mem_Icc x hx).1
  have bmono : ∀ j l, j ≤ l → l ≤ n → b j ≤ b l := by
    intro j l hjl hln
    induction l, hjl using Nat.le_induction with
    | base => exact le_rfl
    | succ l hjl ih => exact le_trans (ih (by omega)) (hbm l (by omega))
  have hlo0 : 0 ≤ b i := hb0 ▸ bmono 0 i (Nat.zero_le _) hi.le
  have hlohi : b i ≤ b (i + 1) := hbm i hi
  have hhi1 : b (i + 1) ≤ 1 := hbn ▸ bmono (i + 1) n hi le_rfl
  have hpdef : ∀ s, sigProb unifUnit π s = ∫ θ in Icc (0:ℝ) 1, π.sig s θ := fun s => rfl
  have hmdef : ∀ s, postMean unifUnit π s =
      (sigProb unifUnit π s)⁻¹ * ∫ θ in Icc (0:ℝ) 1, π.sig s θ * θ := fun s => rfl
  have hpnn : ∀ s, 0 ≤ sigProb unifUnit π s := fun s =>
    setIntegral_nonneg measurableSet_Icc fun θ _ => π.sig_nonneg s θ
  have hzero : ∀ s, sigProb unifUnit π s = 0 →
      ∀ᵐ θ ∂(volume.restrict (Icc (0:ℝ) 1)), π.sig s θ = 0 := by
    intro s hs
    rw [hpdef, integral_eq_zero_iff_of_nonneg (fun θ => π.sig_nonneg s θ) (intOn_sig π s 0 1)] at hs
    exact hs.mono fun θ h => by simpa using h
  have hsupp' : ∀ s, ∀ᵐ θ ∂(volume.restrict (Icc (0:ℝ) 1)),
      θ ∉ Icc (b (part s)) (b (part s + 1)) → π.sig s θ = 0 := hsupp
  set S := Finset.univ.filter (fun s => (part s : ℕ) = i ∧ 0 < sigProb unifUnit π s) with hSdef
  have hcover : ∀ᵐ θ ∂(volume.restrict (Icc (0:ℝ) 1)), θ ∈ Ioo (b i) (b (i + 1)) →
      ∑ s ∈ S, π.sig s θ = 1 := by
    have hall : ∀ᵐ θ ∂(volume.restrict (Icc (0:ℝ) 1)), ∀ s,
        (θ ∉ Icc (b (part s)) (b (part s + 1)) → π.sig s θ = 0) ∧
        (sigProb unifUnit π s = 0 → π.sig s θ = 0) := by
      rw [ae_all_iff]; intro s
      by_cases h : sigProb unifUnit π s = 0
      · filter_upwards [hsupp' s, hzero s h] with θ h1 h2; exact ⟨h1, fun _ => h2⟩
      · filter_upwards [hsupp' s] with θ h1; exact ⟨h1, fun h' => absurd h' h⟩
    filter_upwards [hall] with θ hθ hθI
    rw [← π.sum_sig θ, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun s => (part s : ℕ) = i ∧ 0 < sigProb unifUnit π s)]
    have : ∑ s ∈ Finset.univ.filter (fun s => ¬((part s : ℕ) = i ∧ 0 < sigProb unifUnit π s)),
        π.sig s θ = 0 := by
      apply Finset.sum_eq_zero; intro s hs; rw [Finset.mem_filter] at hs
      by_cases hps : (part s : ℕ) = i
      · have : sigProb unifUnit π s = 0 :=
          le_antisymm (not_lt.mp fun h => hs.2 ⟨hps, h⟩) (hpnn s)
        exact (hθ s).2 this
      · apply (hθ s).1; intro hmem
        have hj := (part s).isLt
        rcases Nat.lt_or_gt_of_ne hps with h | h
        · have := bmono ((part s : ℕ) + 1) i (by omega) hi.le; linarith [hmem.2, hθI.1]
        · have := bmono (i + 1) (part s) (by omega) hj.le; linarith [hmem.1, hθI.2]
    rw [this, add_zero]
  have hcoverV : ∀ᵐ θ ∂volume, θ ∈ Icc (b i) (b (i + 1)) → θ ≠ b i → θ ≠ b (i + 1) →
      ∑ s ∈ S, π.sig s θ = 1 := by
    rw [ae_restrict_iff' measurableSet_Icc] at hcover
    filter_upwards [hcover] with θ h hθ h1 h2
    exact h ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      ⟨lt_of_le_of_ne hθ.1 (Ne.symm h1), lt_of_le_of_ne hθ.2 h2⟩
  have hrestr : ∀ s, (part s : ℕ) = i → ∀ f : ℝ → ℝ,
      ∫ θ in Icc (0:ℝ) 1, π.sig s θ * f θ = ∫ θ in Icc (b i) (b (i + 1)), π.sig s θ * f θ := by
    intro s hs f
    apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Icc.nullMeasurableSet
      (Icc_subset_Icc hlo0 hhi1)
    have := hsupp' s; rw [ae_restrict_iff' measurableSet_Icc] at this
    filter_upwards [this] with θ h hθ
    rw [h hθ.1 (by rw [hs]; exact hθ.2), zero_mul]
  have hIccInt : ∀ f : ℝ → ℝ, ∫ θ in Icc (b i) (b (i + 1)), f θ = ∫ θ in b i..b (i + 1), f θ := by
    intro f; rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlohi]
  have hcontrib : ∑ s ∈ Finset.univ.filter (fun s => (part s : ℕ) = i),
      sigProb unifUnit π s * u (postMean unifUnit π s) =
      ∑ s ∈ S, sigProb unifUnit π s * u (postMean unifUnit π s) := by
    rw [hSdef, ← Finset.filter_filter]; symm
    apply Finset.sum_filter_of_ne; intro s _ hne; by_contra hneg; apply hne
    rw [le_antisymm (not_lt.mp hneg) (hpnn s), zero_mul]
  have hcardS : S.card ≤ 2 := by
    have := hcard ⟨i, hi⟩
    rw [hSdef]; convert this using 2; ext s; simp [Fin.ext_iff]
  have hmemS : ∀ s ∈ S, (part s : ℕ) = i ∧ 0 < sigProb unifUnit π s := fun s hs => by
    rw [hSdef, Finset.mem_filter] at hs; exact hs.2
  rw [hcontrib]
  rcases (by omega : S.card = 0 ∨ S.card = 1 ∨ S.card = 2) with h0 | h1 | h2
  · -- no signal: degenerate interval
    have hS0 : S = ∅ := Finset.card_eq_zero.mp h0
    have hnull : volume (Ioo (b i) (b (i + 1))) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hcoverV] with θ h hθ
      have := h ⟨hθ.1.le, hθ.2.le⟩ (ne_of_gt hθ.1) (ne_of_lt hθ.2)
      rw [hS0, Finset.sum_empty] at this; norm_num at this
    have hle : b (i + 1) ≤ b i := by
      rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hnull; linarith
    refine ⟨0, fun _ => b i, rfl, le_antisymm hlohi hle ▸ rfl, by simp, by simp, ?_⟩
    rw [hS0]; simp
  · -- one signal
    obtain ⟨s, hS1⟩ := Finset.card_eq_one.mp h1
    have hs := hmemS s (by rw [hS1]; exact Finset.mem_singleton_self s)
    have hone : ∀ f : ℝ → ℝ, ∫ θ in Icc (0:ℝ) 1, π.sig s θ * f θ = ∫ θ in b i..b (i + 1), f θ := by
      intro f
      rw [hrestr s hs.1 f, ← hIccInt]
      apply setIntegral_congr_ae measurableSet_Icc
      filter_upwards [hcoverV, volume.ae_ne (b i), volume.ae_ne (b (i + 1))] with θ h hne1 hne2 hθ
      have := h hθ hne1 hne2
      rw [hS1, Finset.sum_singleton] at this
      rw [this, one_mul]
    have hP : sigProb unifUnit π s = b (i + 1) - b i := by
      rw [hpdef]; have := hone (fun _ => 1); simp only [mul_one] at this
      rw [this]; simp
    have hQ : ∫ θ in Icc (0:ℝ) 1, π.sig s θ * θ = (b (i + 1) ^ 2 - b i ^ 2) / 2 := by
      rw [hone (fun θ => θ), integral_id]
    refine ⟨1, fun j => if j = 0 then b i else b (i + 1), by simp, by simp, ?_, by omega, ?_⟩
    · intro j hj; interval_cases j; simp [hlohi]
    · rw [hS1, Finset.sum_singleton, hmdef, hP, hQ]
      simp only [Finset.sum_range_one, if_true, one_ne_zero, if_false, zero_add]
      have := term_alg 1 (b i) (b (i + 1)) one_pos hlohi u
      simp only [inv_one, one_mul] at this
      rw [this]
      have := mul_nonneg (sub_nonneg.mpr hlohi)
        (hu0 ((b i + b (i + 1)) / 2) ⟨by linarith, by linarith⟩)
      linarith
  · -- two signals: apply Lemma 3.1
    obtain ⟨s1, s2, hne, hS2⟩ := Finset.card_eq_two.mp h2
    have hs1 := hmemS s1 (by rw [hS2]; simp)
    have hs2 := hmemS s2 (by rw [hS2]; simp)
    have hlt : b i < b (i + 1) := by
      rcases eq_or_lt_of_le hlohi with h | h
      · exfalso
        have := hrestr s1 hs1.1 (fun _ => 1)
        simp only [mul_one] at this
        rw [hIccInt, ← h, intervalIntegral.integral_same, ← hpdef] at this
        linarith [hs1.2]
      · exact h
    set ℓ := b (i + 1) - b i with hℓdef
    have hℓ : 0 < ℓ := by linarith
    obtain ⟨π₃, ⟨c, hc0, hc3, hcm, hcell⟩, hineq⟩ :=
      ExplainInfoDesign.lemma_3_1 u hu (b i) (b (i + 1)) hlo0 hlt hhi1 (two π s1)
    have hval3 := part_value (b i) (b (i + 1)) hlt π₃ c hc0 hc3 hcm hcell u
    have hsig0 : ∀ θ, (two π s1).sig 0 θ = π.sig s1 θ := fun θ => by simp [two]
    have hsig1 : ∀ θ, (two π s1).sig 1 θ = 1 - π.sig s1 θ := fun θ => by simp [two]
    have hI0 : ∀ f : ℝ → ℝ, ∫ θ in Icc (b i) (b (i + 1)), (two π s1).sig 0 θ * f θ =
        ∫ θ in Icc (0:ℝ) 1, π.sig s1 θ * f θ := by
      intro f; simp only [hsig0]; rw [hrestr s1 hs1.1 f]
    have hI1 : ∀ f : ℝ → ℝ, ∫ θ in Icc (b i) (b (i + 1)), (two π s1).sig 1 θ * f θ =
        ∫ θ in Icc (0:ℝ) 1, π.sig s2 θ * f θ := by
      intro f; simp only [hsig1]; rw [hrestr s2 hs2.1 f]
      apply setIntegral_congr_ae measurableSet_Icc
      filter_upwards [hcoverV, volume.ae_ne (b i), volume.ae_ne (b (i + 1))] with θ h hne1 hne2 hθ
      have := h hθ hne1 hne2
      rw [hS2, Finset.sum_pair hne] at this
      rw [show 1 - π.sig s1 θ = π.sig s2 θ by linarith]
    have hnu : ∀ f : ℝ → ℝ, ∫ θ, f θ ∂((ENNReal.ofReal ℓ)⁻¹ • volume.restrict (Icc (b i) (b (i + 1))))
        = ℓ⁻¹ * ∫ θ in Icc (b i) (b (i + 1)), f θ := fun f => integral_nu _ _ hlt f
    have hkey : ∀ x y : ℝ, (ℓ⁻¹ * x)⁻¹ * (ℓ⁻¹ * y) = x⁻¹ * y := fun x y => by
      rw [mul_inv, inv_inv]
      calc ℓ * x⁻¹ * (ℓ⁻¹ * y) = (ℓ * ℓ⁻¹) * (x⁻¹ * y) := by ring
        _ = x⁻¹ * y := by rw [mul_inv_cancel₀ hℓ.ne', one_mul]
    have hexp2 : expUtil ((ENNReal.ofReal ℓ)⁻¹ • volume.restrict (Icc (b i) (b (i + 1))))
        u (two π s1) = ℓ⁻¹ * (sigProb unifUnit π s1 * u (postMean unifUnit π s1) +
          sigProb unifUnit π s2 * u (postMean unifUnit π s2)) := by
      simp only [expUtil, sigProb, postMean, smul_eq_mul, Fin.sum_univ_two, hnu]
      have a0 := hI0 (fun _ => 1); have a1 := hI1 (fun _ => 1)
      simp only [mul_one] at a0 a1
      rw [a0, a1, hI0 (fun θ => θ), hI1 (fun θ => θ), hkey, hkey]
      have e : (unifUnit : Measure ℝ) = volume.restrict (Icc (0:ℝ) 1) := rfl
      rw [e]; ring
    refine ⟨3, c, hc0, hc3, hcm, by omega, ?_⟩
    rw [hS2, Finset.sum_pair hne]
    rw [hexp2, hval3] at hineq
    have := mul_le_mul_of_nonneg_left hineq hℓ.le
    calc 2 / 3 * (sigProb unifUnit π s1 * u (postMean unifUnit π s1) +
          sigProb unifUnit π s2 * u (postMean unifUnit π s2))
        = ℓ * (2 / 3 * (ℓ⁻¹ * (sigProb unifUnit π s1 * u (postMean unifUnit π s1) +
          sigProb unifUnit π s2 * u (postMean unifUnit π s2)))) := by field_simp
      _ ≤ ℓ * (ℓ⁻¹ * ∑ j ∈ Finset.range 3, (c (j + 1) - c j) * u ((c j + c (j + 1)) / 2)) := this
      _ = _ := by field_simp

theorem main (u : ℝ → ℝ) (hu : IsUtility stateInterval u) {K n : ℕ}
    (π : Scheme ℝ K) (b : ℕ → ℝ) (part : Fin K → Fin n) (hπ : IsBiPoolingWith unifUnit π n b part)
    (K' : ℕ) (hK' : 3 * K ≤ 2 * K') :
    ∃ πA : Scheme ℝ K', IsIntervalPartitional K' πA ∧
      (2 / 3 : ℝ) * expUtil unifUnit u π ≤ expUtil unifUnit u πA := by
  have hπ' := hπ
  obtain ⟨hb0, hbn, hbm, hsupp, hcard⟩ := hπ
  have hKpos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · subst h; have := π.sum_sig 0; simp at this
    · exact h
  have hK'pos : 0 < K' := by omega
  have PER : ∀ i : ℕ, ∃ k : ℕ, ∃ c : ℕ → ℝ, i < n → (c 0 = b i ∧ c k = b (i + 1) ∧
      (∀ j < k, c j ≤ c (j + 1)) ∧
      2 * k ≤ 3 * (Finset.univ.filter
        (fun s => (part s : ℕ) = i ∧ 0 < sigProb unifUnit π s)).card ∧
      2 / 3 * ∑ s ∈ Finset.univ.filter (fun s => (part s : ℕ) = i),
          sigProb unifUnit π s * u (postMean unifUnit π s) ≤
        ∑ j ∈ Finset.range k, (c (j + 1) - c j) * u ((c j + c (j + 1)) / 2)) := by
    intro i
    by_cases hi : i < n
    · obtain ⟨k, c, h⟩ := per u hu π b part hπ' i hi
      exact ⟨k, c, fun _ => h⟩
    · exact ⟨0, fun _ => 0, fun h => absurd h hi⟩
  choose k c hkc using PER
  obtain ⟨hA0, hAN, hAm, hAs⟩ := concat b n k c (fun i hi => (hkc i hi).1)
    (fun i hi => (hkc i hi).2.1) (fun i hi => (hkc i hi).2.2.1)
    (fun x y => (y - x) * u ((x + y) / 2)) n le_rfl
  set A := AA k c (b 0) n with hAdef
  set N := NN k n with hNdef
  have hNK : N ≤ K' := by
    have h1 : 2 * N ≤ 3 * ∑ i ∈ Finset.range n, (Finset.univ.filter
        (fun s => (part s : ℕ) = i ∧ 0 < sigProb unifUnit π s)).card := by
      rw [hNdef, NN, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum; intro i hi
      exact (hkc i (Finset.mem_range.mp hi)).2.2.2.1
    have h2 : ∑ i ∈ Finset.range n, (Finset.univ.filter
        (fun s => (part s : ℕ) = i ∧ 0 < sigProb unifUnit π s)).card ≤ K := by
      have hmap : ((Finset.univ.filter (fun s => 0 < sigProb unifUnit π s) : Finset (Fin K)) :
          Set (Fin K)).MapsTo (fun s => (part s : ℕ)) (Finset.range n) :=
        fun s _ => Finset.mem_range.mpr (part s).isLt
      have := Finset.card_eq_sum_card_fiberwise hmap
      have e : ∀ i, (Finset.univ.filter
          (fun s => (part s : ℕ) = i ∧ 0 < sigProb unifUnit π s)) =
          (Finset.univ.filter (fun s => 0 < sigProb unifUnit π s)).filter
            (fun s => (part s : ℕ) = i) := by
        intro i; rw [Finset.filter_filter]; congr 1; ext s; exact and_comm
      simp only [e]; rw [← this]
      exact le_trans (Finset.card_le_univ _) (by simp)
    omega
  let a : ℕ → ℝ := fun j => A (min j N)
  have ha0 : a 0 = 0 := by simp [a, hA0, hb0]
  have haK : a K' = 1 := by simp [a, min_eq_right hNK, hAN, hbn]
  have hamono : ∀ i < K', a i ≤ a (i + 1) := by
    intro i _
    by_cases h : i < N
    · simp only [a, min_eq_left h.le, min_eq_left (show i + 1 ≤ N by omega)]; exact hAm i h
    · simp only [a, min_eq_right (show N ≤ i by omega), min_eq_right (show N ≤ i + 1 by omega)]
      exact le_rfl
  obtain ⟨πA, hpart, hval⟩ := part_exists u K' hK'pos a ha0 haK hamono
  refine ⟨πA, hpart, ?_⟩
  rw [hval]
  have hsplit : ∑ j ∈ Finset.range K', (a (j + 1) - a j) * u ((a j + a (j + 1)) / 2) =
      ∑ j ∈ Finset.range N, (A (j + 1) - A j) * u ((A j + A (j + 1)) / 2) := by
    obtain ⟨d, hd⟩ : ∃ d, K' = N + d := ⟨K' - N, by omega⟩
    rw [hd, Finset.sum_range_add]
    have hz : ∑ x ∈ Finset.range d, (a (N + x + 1) - a (N + x)) *
        u ((a (N + x) + a (N + x + 1)) / 2) = 0 := by
      apply Finset.sum_eq_zero; intro x _
      simp only [a, min_eq_right (show N ≤ N + x + 1 by omega),
        min_eq_right (show N ≤ N + x by omega), sub_self, zero_mul]
    rw [hz, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.mp hj
    simp only [a, min_eq_left (show j ≤ N by omega), min_eq_left (show j + 1 ≤ N by omega)]
  rw [hsplit, hAs]
  have hexp : expUtil unifUnit u π = ∑ i ∈ Finset.range n,
      ∑ s ∈ Finset.univ.filter (fun s => (part s : ℕ) = i),
        sigProb unifUnit π s * u (postMean unifUnit π s) := by
    simp only [expUtil]
    rw [Finset.sum_fiberwise_of_maps_to (g := fun s => (part s : ℕ))
      (fun s _ => Finset.mem_range.mpr (part s).isLt)]
  rw [hexp, Finset.mul_sum]
  apply Finset.sum_le_sum; intro i hi
  exact (hkc i (Finset.mem_range.mp hi)).2.2.2.2

end T23BP

open ExplainInfoDesign in
theorem solution (u : ℝ → ℝ) (hu : IsUtility stateInterval u) {K n : ℕ}
    (π : Scheme ℝ K) (b : ℕ → ℝ) (part : Fin K → Fin n) (hπ : IsBiPoolingWith unifUnit π n b part)
    (K' : ℕ) (hK' : 3 * K ≤ 2 * K') :
    ∃ πA : Scheme ℝ K', IsIntervalPartitional K' πA ∧
      (2 / 3 : ℝ) * expUtil unifUnit u π ≤ expUtil unifUnit u πA :=
  T23BP.main u hu π b part hπ K' hK'

-- Prove2me | solution 1 for StaticProphetSec.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-07T22:45:01.386031+00:00
-- url     : https://prove2.me/submissions/ff3a1b62-95c6-44c2-b3bd-6ef8e3ff4cb1

import Mathlib
import Definitions.hex_e5.hex_fc.Def_StaticProphetSec_gamma
import Definitions.hex_7b.hex_a6.Def_StaticProphetSec_UT
import Definitions.hex_18.hex_1e.Def_StaticProphetSec_pbE
import Theorems.hex_60.hex_d5.Thm_StaticProphetSec_hoeffding_monotonicity
import Theorems.hex_56.hex_34.Thm_StaticProphetSec_poisson_limit
import Theorems.hex_a5.hex_47.Thm_StaticProphetSec_lemma_7

open StaticProphetSec CommitteeVoting.SingleVoter Filter Topology
open scoped NNReal

private lemma pbPMF_nonneg {ι : Type*} [DecidableEq ι] (q : ι → ℝ) (S : Finset ι)
    (hq : ∀ i ∈ S, 0 ≤ q i ∧ q i ≤ 1) (ℓ : ℕ) :
    0 ≤ pbPMF q S ℓ := by
  unfold pbPMF pbWeight
  apply Finset.sum_nonneg
  intro A hA
  have hsub : A ⊆ S := (Finset.mem_powersetCard.mp hA).1
  apply mul_nonneg
  · exact Finset.prod_nonneg fun i hi => (hq i (hsub hi)).1
  · exact Finset.prod_nonneg fun i hi => sub_nonneg.mpr (hq i (Finset.mem_sdiff.mp hi).1).2

private lemma pbPMF_eq_zero_of_card_lt {ι : Type*} [DecidableEq ι] (q : ι → ℝ) (S : Finset ι)
    {ℓ : ℕ} (h : S.card < ℓ) : pbPMF q S ℓ = 0 := by
  unfold pbPMF
  rw [Finset.powersetCard_eq_empty.mpr h, Finset.sum_empty]

private lemma pbPMF_sum_eq_one {m : ℕ} (q : Fin m → ℝ) :
    ∑ ℓ ∈ Finset.range (m + 1), pbPMF q Finset.univ ℓ = 1 := by
  unfold pbPMF pbWeight
  have h1 : ∑ ℓ ∈ Finset.range (m + 1),
      ∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard ℓ,
        (∏ i ∈ A, q i) * ∏ i ∈ Finset.univ \ A, (1 - q i) =
      ∑ A ∈ (Finset.univ : Finset (Fin m)).powerset,
        (∏ i ∈ A, q i) * ∏ i ∈ Finset.univ \ A, (1 - q i) := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext A
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
        Finset.mem_powerset, Nat.lt_succ_iff]
      constructor
      · rintro ⟨ℓ, _, hsub, _⟩; exact hsub
      · intro hsub; exact ⟨A.card, by simpa using Finset.card_le_card hsub, hsub, rfl⟩
    · intro a _ b _ hab
      exact Finset.disjoint_left.mpr fun A ha hb =>
        hab ((Finset.mem_powersetCard.mp ha).2.symm.trans (Finset.mem_powersetCard.mp hb).2)
  rw [h1]
  have h2 := Finset.prod_add (f := q) (g := fun i => 1 - q i) (Finset.univ : Finset (Fin m))
  simpa [add_sub_cancel] using h2.symm

private lemma UT_eq_one_sub_sum (k ℓ : ℕ) (hk : 1 ≤ k) :
    UT k ℓ = 1 - (1 / (k : ℝ)) * ∑ j ∈ Finset.range k, (if ℓ ≤ j then (1 : ℝ) else 0) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard : (∑ j ∈ Finset.range k, if ℓ ≤ j then (1 : ℝ) else 0) =
      ((Finset.Ico ℓ k).card : ℝ) := by
    rw [Finset.sum_boole]
    congr 2
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    tauto
  rw [hcard, Nat.card_Ico, UT]
  by_cases h : k ≤ ℓ
  · have hsub : k - ℓ = 0 := Nat.sub_eq_zero_of_le h
    rw [hsub, Nat.cast_zero, mul_zero, sub_zero, min_eq_left]
    rw [le_div_iff₀ hk_pos, one_mul]
    exact_mod_cast h
  · push Not at h
    rw [min_eq_right]
    · rw [Nat.cast_sub (le_of_lt h)]
      field_simp [ne_of_gt hk_pos]
      ring
    · rw [div_le_iff₀ hk_pos, one_mul]
      exact_mod_cast le_of_lt h

private lemma pbE_UT_eq_one_sub_sum_pbCDF {m : ℕ} (k : ℕ) (hk : 1 ≤ k) (q : Fin m → ℝ) :
    pbE (UT k) q = 1 - (1 / (k : ℝ)) * ∑ j ∈ Finset.range k, pbCDF q Finset.univ j := by
  unfold pbE
  have h1 : ∑ ℓ ∈ Finset.range (m + 1), UT k ℓ * pbPMF q Finset.univ ℓ =
      ∑ ℓ ∈ Finset.range (m + 1),
        (pbPMF q Finset.univ ℓ -
          (1 / (k : ℝ)) * ∑ j ∈ Finset.range k,
            (if ℓ ≤ j then pbPMF q Finset.univ ℓ else 0)) := by
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [UT_eq_one_sub_sum k ℓ hk, sub_mul, one_mul, mul_assoc, Finset.sum_mul]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [h1, Finset.sum_sub_distrib, pbPMF_sum_eq_one, ← Finset.mul_sum, Finset.sum_comm]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold pbCDF
  rw [← Finset.sum_filter]
  have hfilt : (Finset.range (m + 1)).filter (fun ℓ => ℓ ≤ j) =
      Finset.range (min (m + 1) (j + 1)) := by
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff, Nat.lt_succ_iff]
  rw [hfilt]
  by_cases hjm : j ≤ m
  · have : min (m + 1) (j + 1) = j + 1 := min_eq_right (by omega)
    rw [this]
  · push Not at hjm
    have : min (m + 1) (j + 1) = m + 1 := min_eq_left (by omega)
    rw [this]
    apply Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ j + 1))
    intro ℓ _ hℓ
    simp only [Finset.mem_range] at hℓ
    apply pbPMF_eq_zero_of_card_lt
    simp only [Finset.card_univ, Fintype.card_fin]
    omega

private lemma pbPMF_insert {ι : Type*} [DecidableEq ι] (q : ι → ℝ) (S : Finset ι)
    {i₀ : ι} (hi₀ : i₀ ∉ S) :
    pbPMF q (insert i₀ S) 0 = (1 - q i₀) * pbPMF q S 0 ∧
    ∀ ℓ : ℕ, pbPMF q (insert i₀ S) (ℓ + 1) =
      (1 - q i₀) * pbPMF q S (ℓ + 1) + q i₀ * pbPMF q S ℓ := by
  constructor
  · unfold pbPMF pbWeight
    simp only [Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty, one_mul,
      Finset.sdiff_empty, Finset.prod_insert hi₀]
  · intro ℓ
    unfold pbPMF
    rw [Finset.powersetCard_succ_insert hi₀, Finset.sum_union]
    · rw [Finset.sum_image]
      · rw [Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun A hA => ?_
          have hsub : A ⊆ S := (Finset.mem_powersetCard.mp hA).1
          have hiA : i₀ ∉ A := fun h => hi₀ (hsub h)
          have hsdiff : insert i₀ S \ A = insert i₀ (S \ A) := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hxS, hxA⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hxS, hxA⟩
            · rintro (rfl | ⟨hxS, hxA⟩)
              · exact ⟨Or.inl rfl, hiA⟩
              · exact ⟨Or.inr hxS, hxA⟩
          unfold pbWeight
          rw [hsdiff, Finset.prod_insert (by simp [hi₀])]
          ring
        · refine Finset.sum_congr rfl fun A hA => ?_
          have hsub : A ⊆ S := (Finset.mem_powersetCard.mp hA).1
          have hiA : i₀ ∉ A := fun h => hi₀ (hsub h)
          have hsdiff : insert i₀ S \ insert i₀ A = S \ A := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hxS, hxA⟩
              · exact absurd (Or.inl rfl) hxA
              · exact ⟨hxS, fun h => hxA (Or.inr h)⟩
            · rintro ⟨hxS, hxA⟩
              exact ⟨Or.inr hxS, by rintro (rfl | h); exact hi₀ hxS; exact hxA h⟩
          unfold pbWeight
          rw [Finset.prod_insert hiA, hsdiff]
          ring
      · intro A hA B hB hAB
        have hiA : i₀ ∉ A := fun h => hi₀ ((Finset.mem_powersetCard.mp hA).1 h)
        have hiB : i₀ ∉ B := fun h => hi₀ ((Finset.mem_powersetCard.mp hB).1 h)
        have := congrArg (fun T => T.erase i₀) hAB
        simpa [Finset.erase_insert hiA, Finset.erase_insert hiB] using this
    · rw [Finset.disjoint_left]
      intro A hA1 hA2
      have hsub : A ⊆ S := (Finset.mem_powersetCard.mp hA1).1
      rcases Finset.mem_image.mp hA2 with ⟨B, _, rfl⟩
      exact hi₀ (hsub (Finset.mem_insert_self i₀ B))

private lemma pbPMF_congr_on {ι : Type*} [DecidableEq ι] {q₁ q₂ : ι → ℝ} (S : Finset ι)
    (h : ∀ i ∈ S, q₁ i = q₂ i) (ℓ : ℕ) : pbPMF q₁ S ℓ = pbPMF q₂ S ℓ := by
  unfold pbPMF pbWeight
  refine Finset.sum_congr rfl fun A hA => ?_
  have hsub : A ⊆ S := (Finset.mem_powersetCard.mp hA).1
  congr 1
  · exact Finset.prod_congr rfl fun i hi => h i (hsub hi)
  · exact Finset.prod_congr rfl fun i hi => by rw [h i (Finset.mem_sdiff.mp hi).1]

private lemma pbE_update_sub {m : ℕ} (f : ℕ → ℝ) (q : Fin m → ℝ) (i₀ : Fin m) (c : ℝ) :
    pbE f (Function.update q i₀ c) - pbE f q =
      (c - q i₀) * ∑ ℓ ∈ Finset.range m,
        (f (ℓ + 1) - f ℓ) * pbPMF q (Finset.univ.erase i₀) ℓ := by
  let S : Finset (Fin m) := Finset.univ.erase i₀
  have hi₀ : i₀ ∉ S := Finset.notMem_erase i₀ Finset.univ
  have huniv : insert i₀ S = Finset.univ := Finset.insert_erase (Finset.mem_univ i₀)
  have hScard : S.card < m := by
    have : S.card = m - 1 := by simp [S]
    have hm : 0 < m := Fin.pos i₀
    omega
  have hdecomp : ∀ (u : Fin m → ℝ),
      pbE f u = (∑ ℓ ∈ Finset.range m, f ℓ * pbPMF u S ℓ) +
        u i₀ * ∑ ℓ ∈ Finset.range m, (f (ℓ + 1) - f ℓ) * pbPMF u S ℓ := by
    intro u
    unfold pbE
    rw [Finset.sum_range_succ']
    have h0 := (pbPMF_insert u S hi₀).1
    have hsucc := (pbPMF_insert u S hi₀).2
    rw [huniv] at h0 hsucc
    rw [h0]
    have hsum1 : ∑ ℓ ∈ Finset.range m, f (ℓ + 1) * pbPMF u Finset.univ (ℓ + 1) =
        (1 - u i₀) * (∑ ℓ ∈ Finset.range m, f (ℓ + 1) * pbPMF u S (ℓ + 1)) +
        u i₀ * (∑ ℓ ∈ Finset.range m, f (ℓ + 1) * pbPMF u S ℓ) := by
      simp_rw [hsucc, mul_add, Finset.sum_add_distrib]
      rw [Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun ℓ _ => by ring
    rw [hsum1]
    have hshift : f 0 * ((1 - u i₀) * pbPMF u S 0) +
        (1 - u i₀) * ∑ ℓ ∈ Finset.range m, f (ℓ + 1) * pbPMF u S (ℓ + 1) =
        (1 - u i₀) * ∑ ℓ ∈ Finset.range m, f ℓ * pbPMF u S ℓ := by
      have hr : ∑ ℓ ∈ Finset.range (m + 1), f ℓ * pbPMF u S ℓ =
          ∑ ℓ ∈ Finset.range m, f ℓ * pbPMF u S ℓ := by
        rw [Finset.sum_range_succ, pbPMF_eq_zero_of_card_lt u S hScard, mul_zero, add_zero]
      rw [← hr, Finset.sum_range_succ']
      ring
    calc
      (1 - u i₀) * (∑ ℓ ∈ Finset.range m, f (ℓ + 1) * pbPMF u S (ℓ + 1)) +
          u i₀ * (∑ ℓ ∈ Finset.range m, f (ℓ + 1) * pbPMF u S ℓ) +
          f 0 * ((1 - u i₀) * pbPMF u S 0)
        = (f 0 * ((1 - u i₀) * pbPMF u S 0) +
            (1 - u i₀) * ∑ ℓ ∈ Finset.range m, f (ℓ + 1) * pbPMF u S (ℓ + 1)) +
          u i₀ * ∑ ℓ ∈ Finset.range m, f (ℓ + 1) * pbPMF u S ℓ := by ring
      _ = (1 - u i₀) * (∑ ℓ ∈ Finset.range m, f ℓ * pbPMF u S ℓ) +
          u i₀ * ∑ ℓ ∈ Finset.range m, f (ℓ + 1) * pbPMF u S ℓ := by rw [hshift]
      _ = (∑ ℓ ∈ Finset.range m, f ℓ * pbPMF u S ℓ) +
          u i₀ * ∑ ℓ ∈ Finset.range m, (f (ℓ + 1) - f ℓ) * pbPMF u S ℓ := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        ring
  rw [hdecomp (Function.update q i₀ c), hdecomp q]
  have hcongr : ∀ ℓ, pbPMF (Function.update q i₀ c) S ℓ = pbPMF q S ℓ := fun ℓ =>
    pbPMF_congr_on S (fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) c q) ℓ
  simp_rw [hcongr, Function.update_self]
  ring

private lemma pbE_mono_of_le {m : ℕ} (f : ℕ → ℝ) (hf : ∀ ℓ, f ℓ ≤ f (ℓ + 1))
    {q₁ q₂ : Fin m → ℝ} (hq₁ : ∀ i, 0 ≤ q₁ i ∧ q₁ i ≤ 1) (hq₂ : ∀ i, 0 ≤ q₂ i ∧ q₂ i ≤ 1)
    (hle : ∀ i, q₁ i ≤ q₂ i) :
    pbE f q₁ ≤ pbE f q₂ := by
  have hind : ∀ s : Finset (Fin m),
      pbE f q₁ ≤ pbE f (fun i => if i ∈ s then q₂ i else q₁ i) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      have hu_eq : (fun i => if i ∈ insert a s then q₂ i else q₁ i) =
          Function.update (fun i => if i ∈ s then q₂ i else q₁ i) a (q₂ a) := by
        ext i
        by_cases hia : i = a
        · subst hia; simp
        · simp [hia]
      let u : Fin m → ℝ := fun i => if i ∈ s then q₂ i else q₁ i
      have hdiff := pbE_update_sub f u a (q₂ a)
      have hu_le : u a ≤ q₂ a := by simp [u, ha, hle a]
      have hu_mem : ∀ i, 0 ≤ u i ∧ u i ≤ 1 := fun i => by
        dsimp only [u]; split_ifs; exact hq₂ i; exact hq₁ i
      have hsum_nn : 0 ≤ ∑ ℓ ∈ Finset.range m,
          (f (ℓ + 1) - f ℓ) * pbPMF u (Finset.univ.erase a) ℓ := by
        apply Finset.sum_nonneg
        intro ℓ _
        exact mul_nonneg (sub_nonneg.mpr (hf ℓ))
          (pbPMF_nonneg u _ (fun i _ => hu_mem i) ℓ)
      have : pbE f u ≤ pbE f (Function.update u a (q₂ a)) := by
        have hnn : 0 ≤ (q₂ a - u a) * ∑ ℓ ∈ Finset.range m,
            (f (ℓ + 1) - f ℓ) * pbPMF u (Finset.univ.erase a) ℓ :=
          mul_nonneg (sub_nonneg.mpr hu_le) hsum_nn
        linarith
      rw [hu_eq]
      exact ih.trans this
  simpa using hind Finset.univ

theorem solution (k n : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hr : pbE (UT k) (fun _ : Fin n => r) = gamma k) :
    r ≤ (k : ℝ) / (n : ℝ) := by
  by_cases hkn_eq : k = n
  · subst hkn_eq
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [div_self hk_ne]
    exact hr1
  have hkn_lt : k < n := lt_of_le_of_ne hkn hkn_eq
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Step 1: Show gamma k ≤ pbE (UT k) (fun _ : Fin n => k / n)
  let a : ℕ → ℝ := fun m => pbE (UT k) (fun _ : Fin m => (k : ℝ) / (m : ℝ))
  have ha_step : ∀ m : ℕ, k ≤ m → a (m + 1) ≤ a m := by
    intro m hkm
    dsimp only [a]
    rw [pbE_UT_eq_one_sub_sum_pbCDF k hk, pbE_UT_eq_one_sub_sum_pbCDF k hk]
    have hsum : ∑ j ∈ Finset.range k,
        pbCDF (fun _ : Fin m => (k : ℝ) / (m : ℝ)) Finset.univ j ≤
        ∑ j ∈ Finset.range k,
        pbCDF (fun _ : Fin (m + 1) => (k : ℝ) / ((m + 1 : ℕ) : ℝ)) Finset.univ j := by
      apply Finset.sum_le_sum
      intro j hj
      exact StaticProphetSec.hoeffding_monotonicity k m j hk hkm (Finset.mem_range.mp hj)
    have h1k : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
    linarith [mul_le_mul_of_nonneg_left hsum h1k]
  have ha_le : ∀ m : ℕ, n ≤ m → a m ≤ a n := by
    intro m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hnm ih => exact (ha_step m (le_trans hkn hnm)).trans ih
  have hUT_bdd : ∃ C : ℝ, ∀ d, |UT k d| ≤ C := by
    refine ⟨1, fun d => ?_⟩
    rw [abs_le]
    unfold UT
    constructor
    · have : (0 : ℝ) ≤ min 1 ((d : ℝ) / (k : ℝ)) := le_min zero_le_one (by positivity)
      linarith
    · exact min_le_left _ _
  have ha_tendsto : Tendsto a atTop (𝓝 (gamma k)) := by
    have hlim := StaticProphetSec.poisson_limit k hk (UT k) hUT_bdd
    have hpois := (StaticProphetSec.lemma_7 k hk).2.1
    rwa [hpois] at hlim
  have hgamma_le : gamma k ≤ a n := by
    apply le_of_tendsto ha_tendsto
    filter_upwards [Filter.eventually_ge_atTop n] with m hm
    exact ha_le m hm
  -- Step 2: Strict monotonicity of p ↦ pbE (UT k) (fun _ : Fin n => p) at p = k / n < r
  by_contra hlt
  push Not at hlt
  let p0 : ℝ := (k : ℝ) / (n : ℝ)
  have hp0_nn : 0 ≤ p0 := by positivity
  have hp0_lt1 : p0 < 1 := by
    dsimp only [p0]
    rw [div_lt_one hn_pos]
    exact_mod_cast hkn_lt
  have hUT_mono : ∀ ℓ, UT k ℓ ≤ UT k (ℓ + 1) := by
    intro ℓ
    unfold UT
    apply min_le_min le_rfl
    gcongr
    exact_mod_cast Nat.le_succ ℓ
  let i0 : Fin n := ⟨0, by omega⟩
  let q_mid : Fin n → ℝ := Function.update (fun _ : Fin n => p0) i0 r
  have hmid_le : pbE (UT k) q_mid ≤ pbE (UT k) (fun _ : Fin n => r) := by
    apply pbE_mono_of_le (UT k) hUT_mono
    · intro i
      dsimp only [q_mid]
      by_cases hi : i = i0
      · subst hi; simp [hr0, hr1]
      · simp [hi, hp0_nn, le_of_lt hp0_lt1]
    · intro _; exact ⟨hr0, hr1⟩
    · intro i
      dsimp only [q_mid]
      by_cases hi : i = i0
      · subst hi; simp
      · simp [hi]; exact le_of_lt hlt
  have hdiff := pbE_update_sub (UT k) (fun _ : Fin n => p0) i0 r
  have hterm0_pos : 0 < (UT k 1 - UT k 0) *
      pbPMF (fun _ : Fin n => p0) (Finset.univ.erase i0) 0 := by
    have hUT_diff : 0 < UT k 1 - UT k 0 := by
      unfold UT
      have h0 : min (1 : ℝ) ((0 : ℕ) / (k : ℝ)) = 0 := by simp
      have h1 : min (1 : ℝ) ((1 : ℕ) / (k : ℝ)) = 1 / (k : ℝ) := by
        rw [Nat.cast_one, min_eq_right]
        rw [div_le_one hk_pos]
        exact_mod_cast hk
      rw [h0, h1, sub_zero]
      positivity
    have hpmf0_pos : 0 < pbPMF (fun _ : Fin n => p0) (Finset.univ.erase i0) 0 := by
      unfold pbPMF pbWeight
      simp only [Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty, one_mul,
        Finset.sdiff_empty]
      exact Finset.prod_pos fun _ _ => sub_pos.mpr hp0_lt1
    exact mul_pos hUT_diff hpmf0_pos
  have hsum_pos : 0 < ∑ ℓ ∈ Finset.range n,
      (UT k (ℓ + 1) - UT k ℓ) * pbPMF (fun _ : Fin n => p0) (Finset.univ.erase i0) ℓ := by
    have h0mem : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have hle_sum : (UT k 1 - UT k 0) *
        pbPMF (fun _ : Fin n => p0) (Finset.univ.erase i0) 0 ≤
        ∑ ℓ ∈ Finset.range n,
          (UT k (ℓ + 1) - UT k ℓ) * pbPMF (fun _ : Fin n => p0) (Finset.univ.erase i0) ℓ := by
      refine Finset.single_le_sum (f := fun ℓ => (UT k (ℓ + 1) - UT k ℓ) *
        pbPMF (fun _ : Fin n => p0) (Finset.univ.erase i0) ℓ) ?_ h0mem
      intro ℓ _
      exact mul_nonneg (sub_nonneg.mpr (hUT_mono ℓ))
        (pbPMF_nonneg _ _ (fun _ _ => ⟨hp0_nn, le_of_lt hp0_lt1⟩) ℓ)
    exact lt_of_lt_of_le hterm0_pos hle_sum
  have hstrict : a n < pbE (UT k) q_mid := by
    have hpos : 0 < pbE (UT k) q_mid - a n := by
      change 0 < pbE (UT k) (Function.update (fun _ : Fin n => p0) i0 r) -
        pbE (UT k) (fun _ : Fin n => p0)
      rw [hdiff]
      exact mul_pos (sub_pos.mpr hlt) hsum_pos
    linarith
  linarith

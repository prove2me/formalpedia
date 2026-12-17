-- Prove2me | solution 1 for LocalDecodersFT.lemma_3_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:16:09.327786+00:00
-- url     : https://prove2.me/submissions/f7dd85c7-ba57-472f-9d75-ca837cb04db5

import Mathlib
import Definitions.hex_72.hex_64.Def_LocalDecodersFT_CADecoder
import Theorems.hex_ac.hex_8b.Thm_LocalDecodersFT_lemma_3_2

open LocalDecodersFT

theorem solution {D ne nm q L : ℕ} (A : CARule D ne nm q) (hA : IsCADecoder A L)
    (hdef : A.IsLinearDefectErosion L) (hmsg : A.IsLinearMessageErosion L) :
    A.IsLinearClusterErosion L := by
  obtain ⟨a, ha1, hda⟩ := hdef
  obtain ⟨b, hb1, hmb⟩ := hmsg
  set v : ℕ := max A.range (A.code.d0 + A.d1) with hv
  set K : ℝ := 1 + A.code.d0 + v * a with hK
  have hv0 : (0 : ℝ) ≤ v := by positivity
  have hd00 : (0 : ℝ) ≤ A.code.d0 := by positivity
  have hK1 : 1 ≤ K := by
    have : (0 : ℝ) ≤ v * a := by positivity
    linarith
  refine ⟨a + b * K + K, by nlinarith, ?_⟩
  intro r hr x E hE
  have hmono : ∀ (y : Site D L) (c c' : ℝ), c ≤ c' → y ∈ ball x c → y ∈ ball x c' :=
    fun y c c' hcc hy => le_trans hy hcc
  obtain ⟨⟨t₁, ht₁, hs₁⟩, hsupp⟩ := hda r hr x E hE
  -- once the defects are gone they never come back, and the corrections freeze
  have factA : ∀ d, (∀ y, (A.traj E (t₁ + d) y).s = 0) ∧ A.corr E (t₁ + d) = A.corr E t₁ := by
    intro d
    induction d with
    | zero => exact ⟨hs₁, rfl⟩
    | succ d ih =>
      obtain ⟨hs, hc⟩ := ih
      have hc' : A.corr E (t₁ + (d + 1)) = A.corr E (t₁ + d) := by
        funext qb
        by_contra hne
        obtain ⟨y', _, hy'⟩ := hA.defect_gated E (t₁ + d) qb.1 qb.2 hne
        rw [hs y'] at hy'
        exact zero_ne_one hy'
      refine ⟨?_, hc'.trans hc⟩
      intro y
      rw [hA.syndrome_consistent, hc', ← hA.syndrome_consistent]
      exact hs y
  have hsT : ∀ t, t₁ ≤ t → ∀ y, (A.traj E t y).s = 0 := by
    intro t ht y
    obtain ⟨d, rfl⟩ : ∃ d, t = t₁ + d := ⟨t - t₁, by omega⟩
    exact (factA d).1 y
  -- the light cone up to time t₁
  have hcone : ∀ t, t ≤ t₁ → ∀ y, (A.traj E t y).m ≠ 0 → y ∈ ball x (K * r) := by
    intro t ht y hy
    obtain ⟨hlm, -, -⟩ := lemma_3_2 A hA x r (by linarith) E hE t
    apply hmono y _ _ _ (hlm y hy)
    have ht' : (t : ℝ) ≤ a * r := le_trans (by exact_mod_cast ht) ht₁
    have h1 : (v : ℝ) * t ≤ v * (a * r) := mul_le_mul_of_nonneg_left ht' hv0
    have h2 : (A.code.d0 : ℝ) ≤ A.code.d0 * r := by nlinarith
    rw [hK]
    nlinarith
  set r' : ℝ := K * r with hr'
  have hr'1 : 1 ≤ r' := by nlinarith
  obtain ⟨hmdead, hmball⟩ := hmb t₁ r' hr'1 x E (fun t ht y => hsT t ht y)
    (fun y hy => hcone t₁ le_rfl y hy)
  have hKr : K * r ≤ (a + b * K + K) * r := by nlinarith
  have hbKr : b * (K * r) ≤ (a + b * K + K) * r := by nlinarith
  have har : a * r ≤ (a + b * K + K) * r := by nlinarith
  have habr : a * r + b * (K * r) ≤ (a + b * K + K) * r := by nlinarith
  refine ⟨?_, fun t => fun qb hqb => hmono qb.1 _ _ har ((hsupp t).1 qb hqb), ?_⟩
  · intro t y hy
    rcases hy with hs | hm
    · have ht : t < t₁ := by
        by_contra h
        exact hs (hsT t (not_lt.mp h) y)
      refine ⟨hmono y _ _ har ((hsupp t).2 y hs), ?_⟩
      have : (t : ℝ) ≤ t₁ := by exact_mod_cast ht.le
      linarith
    · by_cases ht : t ≤ t₁
      · refine ⟨hmono y _ _ hKr (hcone t ht y hm), ?_⟩
        have : (t : ℝ) ≤ t₁ := by exact_mod_cast ht
        linarith
      · have ht' : t₁ ≤ t := by omega
        refine ⟨hmono y _ _ hbKr (hmball t ht' y hm), ?_⟩
        by_contra hlt
        have hlt' : (t₁ : ℝ) + b * r' ≤ t := by
          have : (a + b * K + K) * r < t := not_le.mp hlt
          linarith
        exact hm (hmdead t hlt' y)
  · intro t t' ht htt'
    have ht1 : t₁ ≤ t := by
      have : (t₁ : ℝ) ≤ t := by linarith
      exact_mod_cast this
    obtain ⟨d, rfl⟩ : ∃ d, t = t₁ + d := ⟨t - t₁, by omega⟩
    obtain ⟨d', rfl⟩ : ∃ d', t' = t₁ + d' := ⟨t' - t₁, by omega⟩
    rw [(factA d').2, (factA d).2]

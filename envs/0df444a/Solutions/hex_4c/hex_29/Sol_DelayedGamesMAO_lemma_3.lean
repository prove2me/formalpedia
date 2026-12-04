-- Prove2me | solution 1 for DelayedGamesMAO.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T03:01:03.261571+00:00
-- url     : https://prove2.me/submissions/f4de8445-6628-49b7-b516-7b556d9049ea

import Mathlib
import Definitions.hex_a4.hex_d8.Def_DelayedGamesMAO_observed
import Definitions.hex_70.hex_90.Def_DelayedGamesMAO_sigmaMax
import Definitions.hex_ec.hex_f7.Def_DelayedGamesMAO_qmax

set_option autoImplicit false

open DelayedGamesMAO

theorem solution (T : ℕ) (hT : 1 ≤ T) (d : ℕ → ℕ) (hd : ∀ t ∈ Finset.Icc 1 T, t + d t ≤ T)
    (s : ℕ → ℕ)
    (hs : ∀ t ∈ Finset.Icc 1 (T + 1),
      (observed d t \ (Finset.Icc 1 (t - 1)).image s).Nonempty →
        s t ∈ observed d t \ (Finset.Icc 1 (t - 1)).image s)
    (hs0 : ∀ t ∈ Finset.Icc 1 (T + 1),
      observed d t \ (Finset.Icc 1 (t - 1)).image s = ∅ → s t = 0) :
    ((Finset.Icc 1 T).filter (fun t => s (t + 1) = 0)).card ≤ sigmaMax d T ∧
      ((Finset.Icc 1 T).filter (fun t => s t = 0)).card ≤ qmax d T := by
  have hZ : ∀ u ∈ Finset.Icc 1 (T + 1), s u = 0 →
      ((Finset.Icc 1 (u - 1)).filter (fun r => s r = 0)).card ≤ (pending d u).card := by
    intro u hu hsu
    have hempty : observed d u \ (Finset.Icc 1 (u - 1)).image s = ∅ := by
      by_contra hne
      have := hs u hu (Finset.nonempty_iff_ne_empty.mpr hne)
      rw [hsu] at this
      simp [observed] at this
    rw [Finset.sdiff_eq_empty_iff_subset] at hempty
    have hsub : observed d u ⊆
        ((Finset.Icc 1 (u - 1)).filter (fun r => ¬ s r = 0)).image s := by
      intro y hy
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (hempty hy)
      refine Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, ?_⟩, rfl⟩
      simp only [observed, Finset.mem_filter, Finset.mem_Icc] at hy
      omega
    have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
    have h2 := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 (u - 1))
      (p := fun r => s r = 0)
    have h3 := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 (u - 1))
      (p := fun r => r + d r < u)
    have h4 : (Finset.Icc 1 (u - 1)).filter (fun r => ¬ r + d r < u) = pending d u := by
      unfold pending
      apply Finset.filter_congr
      intro r _
      omega
    rw [h4] at h3
    have h5 : (Finset.Icc 1 (u - 1)).filter (fun r => r + d r < u) = observed d u := rfl
    rw [h5] at h3
    omega
  have hs1 : s 1 = 0 := hs0 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (by simp [observed])
  constructor
  · obtain ⟨F, hF⟩ : ∃ F, F = (Finset.Icc 1 T).filter (fun t => s (t + 1) = 0) := ⟨_, rfl⟩
    rw [← hF]
    rcases Finset.eq_empty_or_nonempty F with he | hne
    · rw [he]; simp
    · obtain ⟨ts, hts⟩ : ∃ ts, ts = F.max' hne := ⟨_, rfl⟩
      have hmax := Finset.max'_mem F hne
      rw [← hts] at hmax
      have hle : ∀ t ∈ F, t ≤ ts := fun t ht => hts ▸ Finset.le_max' F t ht
      rw [hF, Finset.mem_filter, Finset.mem_Icc] at hmax
      have hZ' := hZ (ts + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hmax.2
      rw [Nat.add_sub_cancel] at hZ'
      have hsub : F.image (· + 1) ⊆
          insert (ts + 1) (((Finset.Icc 1 ts).filter (fun r => s r = 0)).erase 1) := by
        intro y hy
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
        have h1 := hle t ht
        rw [hF, Finset.mem_filter, Finset.mem_Icc] at ht
        rcases Nat.lt_or_ge t ts with h | h
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by omega,
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ht.2⟩⟩)
        · have : t = ts := by omega
          rw [this]
          exact Finset.mem_insert_self _ _
      have hc1 : F.card = (F.image (· + 1)).card :=
        (Finset.card_image_of_injective _ (fun a b h => by simpa using h)).symm
      have hc2 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have h1mem : 1 ∈ (Finset.Icc 1 ts).filter (fun r => s r = 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hmax.1.1⟩, hs1⟩
      have hc3 := Finset.card_erase_of_mem h1mem
      have hc4 : 0 < ((Finset.Icc 1 ts).filter (fun r => s r = 0)).card :=
        Finset.card_pos.mpr ⟨1, h1mem⟩
      have hσ : (pending d (ts + 1)).card ≤ sigmaMax d T := by
        rcases Nat.lt_or_ge ts T with h | h
        · show sigma d (ts + 1) ≤ (Finset.Icc 1 T).sup (sigma d)
          exact Finset.le_sup (f := sigma d) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        · have hT' : ts = T := by omega
          rw [hT']
          have : pending d (T + 1) = ∅ := by
            unfold pending
            rw [Nat.add_sub_cancel]
            apply Finset.filter_false_of_mem
            intro r hr
            have := hd r hr
            omega
          rw [this]
          simp
      omega
  · obtain ⟨F, hF⟩ : ∃ F, F = (Finset.Icc 1 T).filter (fun t => s t = 0) := ⟨_, rfl⟩
    rw [← hF]
    have hne : F.Nonempty := ⟨1, by
      rw [hF]; exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hT⟩, hs1⟩⟩
    obtain ⟨ts, hts⟩ : ∃ ts, ts = F.max' hne := ⟨_, rfl⟩
    have hmax := Finset.max'_mem F hne
    rw [← hts] at hmax
    have hle : ∀ t ∈ F, t ≤ ts := fun t ht => hts ▸ Finset.le_max' F t ht
    rw [hF, Finset.mem_filter, Finset.mem_Icc] at hmax
    have hZ' := hZ ts (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hmax.2
    have hsub : F ⊆ insert ts ((Finset.Icc 1 (ts - 1)).filter (fun r => s r = 0)) := by
      intro t ht
      have h1 := hle t ht
      rw [hF, Finset.mem_filter, Finset.mem_Icc] at ht
      rcases Nat.lt_or_ge t ts with h | h
      · exact Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ht.2⟩)
      · have : t = ts := by omega
        rw [this]
        exact Finset.mem_insert_self _ _
    have hc2 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have hq : q d ts = (pending d ts).card + 1 := by
      unfold q active
      rw [Finset.card_insert_of_notMem (by
        simp only [pending, Finset.mem_filter, Finset.mem_Icc]; omega)]
    have hqm : q d ts ≤ qmax d T := by
      show q d ts ≤ (Finset.Icc 1 T).sup (q d)
      exact Finset.le_sup (f := q d) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    omega

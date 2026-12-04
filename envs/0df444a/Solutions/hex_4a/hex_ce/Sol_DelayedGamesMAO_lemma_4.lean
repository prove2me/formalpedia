-- Prove2me | solution 1 for DelayedGamesMAO.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T03:05:08.428235+00:00
-- url     : https://prove2.me/submissions/b0c82007-ebf9-49c1-b41d-88997f56b9eb

import Mathlib
import Definitions.hex_5c.hex_46.Def_TimeVaryingGames_DGF
import Definitions.hex_a4.hex_d8.Def_DelayedGamesMAO_observed
import Definitions.hex_70.hex_90.Def_DelayedGamesMAO_sigmaMax
import Definitions.hex_8e.hex_cc.Def_DelayedGamesMAO_Assumption2

set_option autoImplicit false

open DelayedGamesMAO

namespace DelayedGamesMAOAux

theorem zeros (T : ℕ) (hT : 1 ≤ T) (d : ℕ → ℕ) (hd : ∀ t ∈ Finset.Icc 1 T, t + d t ≤ T)
    (s : ℕ → ℕ)
    (hs : ∀ t ∈ Finset.Icc 1 (T + 1),
      (observed d t \ (Finset.Icc 1 (t - 1)).image s).Nonempty →
        s t ∈ observed d t \ (Finset.Icc 1 (t - 1)).image s)
    (hs0 : ∀ t ∈ Finset.Icc 1 (T + 1),
      observed d t \ (Finset.Icc 1 (t - 1)).image s = ∅ → s t = 0) :
    ((Finset.Icc 1 T).filter (fun t => s (t + 1) = 0)).card ≤ sigmaMax d T := by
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

end DelayedGamesMAOAux

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (W : Set E) (hWne : W.Nonempty) (hWc : IsCompact W) (hWcv : Convex ℝ W)
    (ψ : E → ℝ) (dψ : E → E →L[ℝ] ℝ) (w0 : E) (M : ℝ) (hA2 : Assumption2 W ψ dψ w0 M)
    (T : ℕ) (hT : 1 ≤ T) (d : ℕ → ℕ) (hd : ∀ t ∈ Finset.Icc 1 T, t + d t ≤ T)
    (s : ℕ → ℕ)
    (hs : ∀ t ∈ Finset.Icc 1 (T + 1),
      (observed d t \ (Finset.Icc 1 (t - 1)).image s).Nonempty →
        s t ∈ observed d t \ (Finset.Icc 1 (t - 1)).image s)
    (hs0 : ∀ t ∈ Finset.Icc 1 (T + 1),
      observed d t \ (Finset.Icc 1 (t - 1)).image s = ∅ → s t = 0)
    (w : ℕ → E) (hw0 : w 0 = w0) (hw : ∀ t ∈ Finset.Icc 1 T, w t ∈ W) :
    ∀ u ∈ W, ∑ t ∈ Finset.Icc 1 T,
        (TimeVaryingGames.bregman ψ dψ u (w (s (t + 1))) - TimeVaryingGames.bregman ψ dψ u (w t)) ≤
      M * (sigmaMax d T : ℝ) := by
  intro u hu
  obtain ⟨_, hsc, hM, _, hbd⟩ := hA2
  have hcnt := DelayedGamesMAOAux.zeros T hT d hd s hs hs0
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℝ, ∀ r, D r = TimeVaryingGames.bregman ψ dψ u (w r) :=
    ⟨_, fun _ => rfl⟩
  simp_rw [← hD]
  have hD0 : D 0 ≤ M := by rw [hD, hw0]; exact hbd u hu
  have hDnn : ∀ r ∈ Finset.Icc 1 T, 0 ≤ D r := fun r hr => by
    rw [hD]; exact le_trans (by positivity) (hsc u hu (w r) (hw r hr))
  have hkey : ∀ v ∈ Finset.Icc 1 (T + 1), s v ≠ 0 →
      s v ∈ observed d v \ (Finset.Icc 1 (v - 1)).image s := by
    intro v hv hne
    apply hs v hv
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    exact hne (hs0 v hv he)
  rw [Finset.sum_sub_distrib,
    ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 T) (fun t => s (t + 1) = 0)
      (fun t => D (s (t + 1)))]
  have hZs : ∑ t ∈ (Finset.Icc 1 T).filter (fun t => s (t + 1) = 0), D (s (t + 1)) ≤
      (sigmaMax d T : ℝ) * M := by
    calc ∑ t ∈ (Finset.Icc 1 T).filter (fun t => s (t + 1) = 0), D (s (t + 1))
        = ∑ t ∈ (Finset.Icc 1 T).filter (fun t => s (t + 1) = 0), D 0 :=
          Finset.sum_congr rfl (fun t ht => by rw [(Finset.mem_filter.mp ht).2])
      _ = (((Finset.Icc 1 T).filter (fun t => s (t + 1) = 0)).card : ℝ) * D 0 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((Finset.Icc 1 T).filter (fun t => s (t + 1) = 0)).card : ℝ) * M :=
          mul_le_mul_of_nonneg_left hD0 (Nat.cast_nonneg _)
      _ ≤ (sigmaMax d T : ℝ) * M :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcnt) hM.le
  have hNs : ∑ t ∈ (Finset.Icc 1 T).filter (fun t => ¬ s (t + 1) = 0), D (s (t + 1)) ≤
      ∑ t ∈ Finset.Icc 1 T, D t := by
    have hinj : ∀ x ∈ (Finset.Icc 1 T).filter (fun t => ¬ s (t + 1) = 0),
        ∀ y ∈ (Finset.Icc 1 T).filter (fun t => ¬ s (t + 1) = 0),
        s (x + 1) = s (y + 1) → x = y := by
      intro x hx y hy h
      rw [Finset.mem_filter, Finset.mem_Icc] at hx hy
      by_contra hxy
      rcases Nat.lt_or_gt_of_ne hxy with hlt | hlt
      · have := hkey (y + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hy.2
        rw [Finset.mem_sdiff, Nat.add_sub_cancel] at this
        exact this.2 (Finset.mem_image.mpr ⟨x + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h⟩)
      · have := hkey (x + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hx.2
        rw [Finset.mem_sdiff, Nat.add_sub_cancel] at this
        exact this.2 (Finset.mem_image.mpr
          ⟨y + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h.symm⟩)
    have e : ∑ r ∈ ((Finset.Icc 1 T).filter (fun t => ¬ s (t + 1) = 0)).image
          (fun t => s (t + 1)), D r =
        ∑ t ∈ (Finset.Icc 1 T).filter (fun t => ¬ s (t + 1) = 0), D (s (t + 1)) :=
      Finset.sum_image hinj
    rw [← e]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro r hr
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
      rw [Finset.mem_filter, Finset.mem_Icc] at ht
      have := hkey (t + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) ht.2
      simp only [observed, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc] at this
      rw [Finset.mem_Icc]
      omega
    · intro r hr _
      exact hDnn r hr
  linarith

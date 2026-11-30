-- Prove2me | solution 1 for FoundationsML.ModelSelection.phi_bayes_solution_measurable_selection
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:17:52.453128+00:00
-- url     : https://prove2.me/submissions/31c3a227-a24f-4a52-90a3-19f93852ccab

import Mathlib
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Theorems.hex_ed.hex_48.Thm_FoundationsML_ModelSelection_phi_loss_pointwise_convex

open FoundationsML.ModelSelection

theorem solution {X : Type*} [MeasurableSpace X] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Ioo (0 : ℝ) 1) (Φ : ℝ → ℝ) (hΦ : ConvexOn ℝ Set.univ Φ)
    (hmono : Monotone Φ)
    (hex : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ u : ℝ, ∀ v : ℝ,
      t * Φ (-u) + (1 - t) * Φ u ≤ t * Φ (-v) + (1 - t) * Φ v) :
    ∃ g : X → ℝ, Measurable g ∧
      ∀ x u, PhiLossPointwise η Φ x (g x) ≤ PhiLossPointwise η Φ x u := by
  classical
  let L : ℝ → ℝ → ℝ := fun t u => t * Φ (-u) + (1 - t) * Φ u
  let M : ℝ → Set ℝ := fun t => {u | ∀ v, L t u ≤ L t v}
  have hLc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ConvexOn ℝ Set.univ (L t) := by
    intro t ht
    exact phi_loss_pointwise_convex (fun _ : Unit => t) Φ hΦ () ht
  have hLcont : ∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous (L t) := by
    intro t ht
    have := (hLc t ht).continuousOn_interior
    rw [interior_univ] at this
    exact continuousOn_univ.mp this
  have hMclosed : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsClosed (M t) := by
    intro t ht
    have : M t = ⋂ v, {u | L t u ≤ L t v} := by ext u; simp [M]
    rw [this]
    exact isClosed_iInter (fun v => isClosed_le (hLcont t ht) continuous_const)
  have hMconv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ a ∈ M t, ∀ b ∈ M t, ∀ w, a ≤ w → w ≤ b → w ∈ M t := by
    intro t ht a ha b hb w haw hwb v
    have hseg : w ∈ segment ℝ a b := by
      rw [segment_eq_Icc (haw.trans hwb)]; exact ⟨haw, hwb⟩
    have := (hLc t ht).le_max_of_mem_segment (Set.mem_univ a) (Set.mem_univ b) hseg
    exact this.trans (max_le (ha v) (hb v))
  have hlat : ∀ t t', t < t' → ∀ u ∈ M t, ∀ u' ∈ M t', u' < u → u' ∈ M t ∧ u ∈ M t' := by
    intro t t' htt u hu u' hu' hlt
    have hD : Φ (-u) - Φ u ≤ Φ (-u') - Φ u' := by
      have := hmono (show -u ≤ -u' by linarith)
      have := hmono hlt.le
      linarith
    have hid : (L t u' - L t u) + (L t' u - L t' u') =
        (t' - t) * ((Φ (-u) - Φ u) - (Φ (-u') - Φ u')) := by
      simp only [L]; ring
    have hneg : (t' - t) * ((Φ (-u) - Φ u) - (Φ (-u') - Φ u')) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have e1 := hu u'
    have e2 := hu' u
    refine ⟨fun v => ?_, fun v => ?_⟩
    · have := hu v; linarith
    · have := hu' v; linarith
  let s : ℝ → ℝ := fun t =>
    if (0 : ℝ) ∈ M t then 0 else if ∃ u ∈ M t, 0 < u then sInf (M t) else sSup (M t)
  -- sign structure of M t when 0 ∉ M t
  have hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, (0 : ℝ) ∉ M t → (∃ u ∈ M t, 0 < u) →
      ∀ w ∈ M t, 0 < w := by
    intro t ht h0 ⟨u, hu, hu0⟩ w hw
    by_contra hw0
    rw [not_lt] at hw0
    exact h0 (hMconv t ht w hw u hu 0 hw0 hu0.le)
  have hneg' : ∀ t, (¬ ∃ u ∈ M t, 0 < u) → ∀ w ∈ M t, w ≤ 0 := by
    intro t hn w hw
    by_contra hw0
    rw [not_le] at hw0
    exact hn ⟨w, hw, hw0⟩
  have hsmem : ∀ t ∈ Set.Ioo (0 : ℝ) 1, s t ∈ M t := by
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    obtain ⟨u0, hu0⟩ := hex t ht
    have hne : (M t).Nonempty := ⟨u0, hu0⟩
    simp only [s]
    split_ifs with h0 hp
    · exact h0
    · exact (hMclosed t ht').csInf_mem hne ⟨0, fun w hw => (hpos t ht' h0 hp w hw).le⟩
    · exact (hMclosed t ht').csSup_mem hne ⟨0, hneg' t hp⟩
  have hsmono : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ t' ∈ Set.Ioo (0 : ℝ) 1, t ≤ t' → s t ≤ s t' := by
    intro t ht t' ht' htt
    rcases htt.eq_or_lt with rfl | htt
    · exact le_rfl
    have hti : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hti' : t' ∈ Set.Icc (0 : ℝ) 1 := ⟨ht'.1.le, ht'.2.le⟩
    by_contra hcon
    rw [not_le] at hcon
    have ha := hsmem t ht
    have hb := hsmem t' ht'
    obtain ⟨hbM, haM⟩ := hlat t t' htt (s t) ha (s t') hb hcon
    by_cases h0 : (0 : ℝ) ∈ M t
    · have hst : s t = 0 := by simp only [s]; rw [if_pos h0]
      rw [hst] at haM hcon
      have hst' : s t' = 0 := by simp only [s]; rw [if_pos haM]
      linarith
    · by_cases hp : ∃ u ∈ M t, 0 < u
      · have hst : s t = sInf (M t) := by simp only [s]; rw [if_neg h0, if_pos hp]
        have := csInf_le ⟨0, fun w hw => (hpos t hti h0 hp w hw).le⟩ hbM
        rw [← hst] at this
        linarith
      · have hst : s t = sSup (M t) := by simp only [s]; rw [if_neg h0, if_neg hp]
        have haneg : s t < 0 := lt_of_le_of_ne (hneg' t hp _ ha) (fun h => h0 (h ▸ ha))
        by_cases h0' : (0 : ℝ) ∈ M t'
        · have hst' : s t' = 0 := by simp only [s]; rw [if_pos h0']
          linarith
        · by_cases hp' : ∃ u ∈ M t', 0 < u
          · obtain ⟨u, hu, hu0⟩ := hp'
            exact h0' (hMconv t' hti' (s t) haM u hu 0 haneg.le hu0.le)
          · have hst' : s t' = sSup (M t') := by simp only [s]; rw [if_neg h0', if_neg hp']
            have := le_csSup ⟨0, hneg' t' hp'⟩ haM
            rw [← hst'] at this
            linarith
  let s' : Set.Ioo (0 : ℝ) 1 → ℝ := fun p => s p
  have hs' : Monotone s' := fun p q hpq => hsmono p p.2 q q.2 hpq
  refine ⟨fun x => s (η x), ?_, ?_⟩
  · have : (fun x => s (η x)) = s' ∘ (fun x => (⟨η x, hη x⟩ : Set.Ioo (0 : ℝ) 1)) := rfl
    rw [this]
    exact hs'.measurable.comp (hη_meas.subtype_mk)
  · intro x u
    exact hsmem (η x) (hη x) u

-- Prove2me | solution 1 for LefebvreVariations.efx_two_agents_five_goods
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-12T01:06:24.861503+00:00
-- url     : https://prove2.me/submissions/161332dd-4798-47e0-a966-5b85e1de0a6b

import Mathlib


/-- Two agents with additive valuations `a`, `b` on five goods always admit an EFX allocation.
Agent `a` receives the bundle `S`, agent `b` the complement; EFX means that neither agent values the
other's bundle, after removing any single good from it, above their own bundle. Zero-valued goods
are included in the removals. Source: Plaut and Roughgarden, *Almost envy-freeness with general
valuations*, SIAM J. Discrete Math. 34 (2020), existence for two agents (cited from memory); the
EFX notion is due to Caragiannis, Kurokawa, Moulin, Procaccia, Shah and Wang (2019). -/
theorem solution (a b : Fin 5 → ℝ) (ha : ∀ g, 0 ≤ a g) (hb : ∀ g, 0 ≤ b g) :
    ∃ S : Finset (Fin 5),
      (∀ g ∈ Sᶜ, ∑ h ∈ Sᶜ.erase g, a h ≤ ∑ h ∈ S, a h) ∧
      (∀ g ∈ S, ∑ h ∈ S.erase g, b h ≤ ∑ h ∈ Sᶜ, b h) := by
  classical
  set F : Finset (Finset (Fin 5)) :=
    Finset.univ.filter (fun S => ∑ h ∈ S, b h ≤ ∑ h ∈ Sᶜ, b h) with hF
  have hmem : ∀ T : Finset (Fin 5), T ∈ F ↔ (∑ h ∈ T, b h ≤ ∑ h ∈ Tᶜ, b h) := by
    intro T
    simp [hF]
  have hFne : F.Nonempty := by
    refine ⟨∅, (hmem ∅).mpr ?_⟩
    simp only [Finset.sum_empty]
    exact Finset.sum_nonneg (fun h _ => hb h)
  obtain ⟨S0, hS0F, hS0max⟩ := Finset.exists_max_image F (fun S => ∑ h ∈ S, a h) hFne
  set F2 : Finset (Finset (Fin 5)) :=
    F.filter (fun S => ∑ h ∈ S, a h = ∑ h ∈ S0, a h) with hF2
  have hmem2 : ∀ T : Finset (Fin 5),
      T ∈ F2 ↔ (T ∈ F ∧ (∑ h ∈ T, a h) = ∑ h ∈ S0, a h) := by
    intro T
    simp [hF2]
  have hF2ne : F2.Nonempty := ⟨S0, (hmem2 S0).mpr ⟨hS0F, rfl⟩⟩
  obtain ⟨S, hSF2, hScard⟩ := Finset.exists_max_image F2 Finset.card hF2ne
  obtain ⟨hSF, hSa0⟩ := (hmem2 S).mp hSF2
  have hSfeas : (∑ h ∈ S, b h) ≤ ∑ h ∈ Sᶜ, b h := (hmem S).mp hSF
  have ha_max : ∀ T ∈ F, (∑ h ∈ T, a h) ≤ ∑ h ∈ S, a h := by
    intro T hT
    rw [hSa0]
    exact hS0max T hT
  refine ⟨S, ?_, ?_⟩
  · intro g hg
    by_contra hcon
    push Not at hcon
    have hgS : g ∉ S := Finset.mem_compl.mp hg
    have hcompl1 : (Sᶜ.erase g)ᶜ = insert g S := by
      ext x
      simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_insert]
      tauto
    have hcompl2 : (insert g S)ᶜ = Sᶜ.erase g := by
      ext x
      simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_insert]
      tauto
    have hbT : (∑ h ∈ Sᶜ.erase g, b h) = (∑ h ∈ Sᶜ, b h) - b g := by
      have h := Finset.add_sum_erase Sᶜ b hg
      linarith
    have hbTc : (∑ h ∈ (Sᶜ.erase g)ᶜ, b h) = (∑ h ∈ S, b h) + b g := by
      rw [hcompl1, Finset.sum_insert hgS]
      ring
    have hTnotF : (Sᶜ.erase g) ∉ F := by
      intro hT
      exact absurd (ha_max _ hT) (not_le.mpr hcon)
    have hlt : (∑ h ∈ S, b h) + b g < (∑ h ∈ Sᶜ, b h) - b g := by
      have hnot : ¬ ((∑ h ∈ Sᶜ.erase g, b h) ≤ ∑ h ∈ (Sᶜ.erase g)ᶜ, b h) :=
        fun h => hTnotF ((hmem _).mpr h)
      rw [hbT, hbTc] at hnot
      exact not_le.mp hnot
    have hT'F : insert g S ∈ F := by
      apply (hmem _).mpr
      rw [hcompl2, hbT, Finset.sum_insert hgS]
      linarith
    have haT' : (∑ h ∈ insert g S, a h) ≤ ∑ h ∈ S, a h := ha_max _ hT'F
    have hsumT' : (∑ h ∈ insert g S, a h) = a g + ∑ h ∈ S, a h :=
      Finset.sum_insert hgS
    have hag : a g = 0 := by linarith [ha g]
    have hT'F2 : insert g S ∈ F2 := by
      apply (hmem2 _).mpr
      refine ⟨hT'F, ?_⟩
      rw [hsumT', hag, zero_add, hSa0]
    have hcard : (insert g S).card ≤ S.card := hScard _ hT'F2
    rw [Finset.card_insert_of_notMem hgS] at hcard
    omega
  · intro g hg
    have h := Finset.add_sum_erase S b hg
    linarith [hb g]


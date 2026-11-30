-- Prove2me | solution 1 for SPGT.S58.crst_7_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:30:00.435344+00:00
-- url     : https://prove2.me/submissions/7f793a28-6d5e-49c5-9f0f-835581c30625

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_3d.hex_0e.Def_SPGT_S58f
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem
import Theorems.hex_0d.hex_90.Thm_SPGT_S58_crst_7_5_claim2
import Theorems.hex_1c.hex_01.Thm_SPGT_S58_crst_7_5_final

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT SPGT.S58

theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (R : W → W → List V) (hR : IsAppearance J G R)
    (hO : IsOvershadowed J G R) :
    EnlargementAppearsNondeg J G ∨ AdmitsBalancedSkewPartition G := by
  classical
  obtain ⟨c₁, c₂, hc, hodd, h3, y, hy1, hy2⟩ := hO
  have hy : IsDominant J G R c₁ c₂ y := ⟨hy1, hy2⟩
  -- the family of anticonnected sets of dominant vertices containing y
  let P : Finset V → Prop := fun Z => y ∈ Z ∧ IsConnectedSet Gᶜ (↑Z : Set V) ∧
    ∀ z ∈ Z, IsDominant J G R c₁ c₂ z
  have hP0 : P {y} := by
    refine ⟨Finset.mem_singleton_self y, ?_, ?_⟩
    · intro u hu v hv
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
      subst hu; subst hv; exact SimpleGraph.Reachable.refl _
    · intro z hz; rw [Finset.mem_singleton] at hz; subst hz; exact hy
  obtain ⟨Z, hZ, hZmax⟩ := Finset.exists_max_image (Finset.univ.filter P) Finset.card
    ⟨{y}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP0⟩⟩
  rw [Finset.mem_filter] at hZ
  obtain ⟨-, hyZ, hZc, hZd⟩ := hZ
  have hYmax : IsMaxDomSet J G R c₁ c₂ (↑Z : Set V) := by
    refine ⟨hZc, fun z hz => hZd z hz, ?_⟩
    intro Y' hsub hc' hd'
    let Z' : Finset V := Finset.univ.filter (fun v => v ∈ Y')
    have hZ'eq : (↑Z' : Set V) = Y' := by ext v; simp [Z']
    have hPZ' : P Z' := by
      refine ⟨?_, ?_, ?_⟩
      · simp only [Z', Finset.mem_filter, Finset.mem_univ, true_and]; exact hsub hyZ
      · rw [hZ'eq]; exact hc'
      · intro z hz
        simp only [Z', Finset.mem_filter, Finset.mem_univ, true_and] at hz
        exact hd' z hz
    have hle := hZmax Z' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPZ'⟩)
    have hsubF : Z ⊆ Z' := by
      intro v hv; simp only [Z', Finset.mem_filter, Finset.mem_univ, true_and]; exact hsub hv
    have heq : Z = Z' := Finset.eq_of_subset_of_card_le hsubF hle
    rw [← hZ'eq, ← heq]
  have hYne : (↑Z : Set V).Nonempty := ⟨y, hyZ⟩
  by_cases hsep : ∀ F : Set V, IsConnectedSet G F → (∀ f ∈ F, f ∉ sepSet J G R c₁ c₂ ↑Z) →
      (∃ f ∈ F, ∃ s ∈ sideS J G R c₁ c₂ ↑Z, G.Adj f s) →
      ¬ ∃ f ∈ F, ∃ t ∈ sideT J G R c₁ c₂ ↑Z, G.Adj f t
  · exact Or.inr (crst_7_5_final G hG J hJ _ hYne R hR c₁ c₂ hc hodd h3 hYmax hsep)
  · push Not at hsep
    obtain ⟨F, hF, hFsep, hFS, hFT⟩ := hsep
    exact crst_7_5_claim2 G hG J hJ _ hYne R hR c₁ c₂ hc hodd h3 hYmax F hF hFsep hFS hFT

-- Prove2me | solution 1 for UpperTheory.V.Fr.frobenius_corner_mem_cone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:41:31.614311+00:00
-- url     : https://prove2.me/submissions/ff98c074-8c85-45e0-ad98-79213ad0b63a

import Definitions.hex_fe.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_CornerUnits
import Definitions.hex_22.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_FrobeniusCornerMemCone
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_30.hex_e8.Thm_UpperTheory_V_Fr_NRep_map_map
import Theorems.hex_a8.hex_55.Thm_UpperTheory_V_Fr_chRep_apply
import Theorems.hex_99.hex_e1.Thm_UpperTheory_V_Fr_cor_one
import Theorems.hex_21.hex_03.Thm_UpperTheory_V_Fr_cor_zero
import Theorems.hex_74.hex_3a.Thm_UpperTheory_V_Fr_w_cor
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.Fr.chRep_apply
attribute [local simp] UpperTheory.V.Fr.cor_one
attribute [local simp] UpperTheory.V.Fr.cor_zero
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right



set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr
namespace UpperTheory.V.Fr
theorem _root_.solution :
    ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsLocalRing O] {F : Frame l (ResidueField O)} (C : Type) [CommRing C] [Algebra O C] [IsCO O C] (K : Type) [CommRing K] [Algebra C K] (ρ : NRep F 3 K) (σ : NRep F 2 K), IsCorner ρ σ → Cone O C ρ → Cone O C σ := by
  intro l _ O _ _ F C _ _ _ K _ _ ρ σ hc hC
  have cinj : Function.Injective cor := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [cor]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g i
    obtain ⟨c, h1, h2⟩ := hC.dg g (cor i)
    exact ⟨c, by rw [h1, hc.r], by rw [h2, w_cor]⟩
  · intro L hs hne
    have hs' : (List.map (fun s => w 3 s.2.1 - w 3 s.2.2) (L.map fun s => (s.1, cor s.2.1, cor s.2.2))).sum = 0 := by
      rw [← hs, List.map_map]
      congr 1
      apply List.map_congr_left
      intro s _
      simp [w_cor]
    have hne' : ∃ s ∈ L.map (fun s => (s.1, cor s.2.1, cor s.2.2)), s.2.1 ≠ s.2.2 := by
      obtain ⟨s, hs1, hs2⟩ := hne
      exact ⟨(s.1, cor s.2.1, cor s.2.2), List.mem_map_of_mem hs1, fun h => hs2 (cinj h)⟩
    obtain ⟨c, hcm, he⟩ := hC.cyc _ hs' hne'
    refine ⟨c, hcm, ?_⟩
    rw [he, List.map_map]
    congr 1
    apply List.map_congr_left
    intro s _
    simp [hc.r]
  · intro i j
    simp only [hc.r]
    exact hC.fg _ _
  · intro i j N
    have e : (fun g => σ.r g i j) = fun g => ρ.r g (cor i) (cor j) := funext fun g => hc.r g i j
    have h := hC.cont (cor i) (cor j) N
    rw [← e] at h
    have e3 : (fun g => (maximalIdeal C ^ N • Submodule.span C (Set.range fun g => σ.r g i j)).mkQ (σ.r g i j)) =
        fun g => (maximalIdeal C ^ N • Submodule.span C (Set.range fun g => σ.r g i j)).mkQ (ρ.r g (cor i) (cor j)) :=
      funext fun g => by rw [hc.r]
    rw [e3]
    exact h
  · obtain ⟨χ, hχ, hχρ⟩ := hC.psi
    refine ⟨fun v i g => χ v (cor i) g, fun v i => ⟨(hχ v (cor i)).1, fun g => ?_⟩, fun v i g => ?_⟩
    · rw [(hχ v (cor i)).2 g, w_cor]
    · rw [hχρ, hc.ψ]
end UpperTheory.V.Fr

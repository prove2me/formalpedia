-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Hz.LeafRoot_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:45:33.816144+00:00
-- url     : https://prove2.me/submissions/dc627616-116e-46e9-8eb5-dfc5a8053ab5

import Definitions.hex_32.hex_49.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHensCutDef
import Definitions.hex_34.hex_6e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRootPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Hz
namespace LateralTheory.CohomologicalPurity.Hz
theorem _root_.solution (h1 : LeafRootStd) (h2 : LeafRootHens) : LeafRoot := by
  intro A _ I f a hf hfa hu
  obtain ⟨S, _, φ, b, he, hr, hs, hb, hba, hext, hlift⟩ := h1 A I f a hf hfa hu
  refine ⟨S, inferInstance, φ, b, ⟨he, hr, hs, ?_⟩, hb, hba⟩
  intro B _ J hJ ψ hIJ
  obtain ⟨c, hc, _, hc1, hc2, huniq⟩ := h2 A B I J hJ ψ hIJ f a hf hfa hu
  obtain ⟨χ, hχ, hχb⟩ := hlift B ψ c hc hc1 hc2
  refine ⟨χ, hχ, fun χ' hχ' => hext B χ' χ (hχ'.trans hχ.symm) ?_⟩
  rw [hχb]
  have hpa : χ' (φ a) = ψ a := by rw [← hχ']; rfl
  apply huniq
  · have h4 : (f.map φ).map χ' = f.map ψ := by rw [Polynomial.map_map, hχ']
    rw [← h4]
    exact Polynomial.IsRoot.map hb
  · have h3 : (I.map φ).map χ' ≤ J := by
      rw [Ideal.map_map, hχ', Ideal.map_le_iff_le_comap]; exact hIJ
    have h5 := h3 (Ideal.mem_map_of_mem χ' hba)
    rwa [map_sub, hpa] at h5
end LateralTheory.CohomologicalPurity.Hz

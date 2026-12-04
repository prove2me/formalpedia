-- Prove2me | solution 1 for DiscreteGroups.sglob.DzTw.isCusp_twFD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:09:33.129178+00:00
-- url     : https://prove2.me/submissions/3f7bb1fb-cb05-41e1-acf5-31190ac4f306

import Mathlib
import Definitions.hex_13.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzMatchCut
import Definitions.hex_4a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrincipalCongruenceFixedVectorsLeSmoothVectors
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_81.hex_63.Def_Development_DiscreteGroups_GlobalIrreducibility_DzTwFin
import Theorems.hex_5f.hex_5b.Thm_DiscreteGroups_sglob_DzTw_simple_of_char
import Theorems.hex_45.hex_28.Thm_DiscreteGroups_sglob_DzTw_char_twFD_mul
import Theorems.hex_4e.hex_26.Thm_DiscreteGroups_sglob_DzTw_res_twFD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial GlobalTheory.GLq GlobalTheory.SmGL CategoryTheory
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzTw
variable {g : ℕ} [Fact g.Prime] {n : ℕ}
namespace DiscreteGroups.sglob.DzTw
theorem _root_.solution (τ : FDRep ℂ (Gn g n)) (χ₀ : (ZMod g)ˣ →* ℂˣ) (hτ : IsCusp τ.character) :
    IsCusp (twFD τ χ₀).character := by
  obtain ⟨hn, ⟨V, hV, hVc⟩, hres⟩ := hτ
  have hsτ : Simple τ := simple_of_char hV (fun x => by rw [hVc, hVc])
  refine ⟨hn, ⟨twFD τ χ₀, simple_of_char hsτ (fun x => char_twFD_mul τ χ₀ x), fun _ => rfl⟩, fun a h0 ha => ?_⟩
  rw [res_twFD τ χ₀ ha]
  exact hres a h0 ha
end DiscreteGroups.sglob.DzTw

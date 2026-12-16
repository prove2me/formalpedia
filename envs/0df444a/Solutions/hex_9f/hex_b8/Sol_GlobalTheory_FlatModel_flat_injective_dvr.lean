-- Prove2me | solution 1 for GlobalTheory.FlatModel.flat_injective_dvr
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T20:28:05.608902+00:00
-- url     : https://prove2.me/submissions/33d8130e-4e2c-4fe2-a389-cd4878ec6103

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_bb.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeCompleteConnected
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlatModel
open GlobalTheory GlobalTheory.FlatModel
theorem _root_.solution {V O : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [CommRing O] [IsDomain O]
    (φ : V →+* O) (hφ : Function.Injective φ) : Flat (Spec.map (CommRingCat.ofHom φ)) := by
  rw [HasRingHomProperty.Spec_iff (P := @Flat)]
  simp only [CommRingCat.hom_ofHom]
  letI := φ.toAlgebra
  change Module.Flat V O
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨⟨a, ha⟩, hax⟩ := (Submodule.mem_torsion_iff x).1 hx
  have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
  have h1 : φ a * x = 0 := hax
  rcases mul_eq_zero.1 h1 with h | h
  · exact absurd (hφ (h.trans φ.map_zero.symm)) ha0
  · exact h

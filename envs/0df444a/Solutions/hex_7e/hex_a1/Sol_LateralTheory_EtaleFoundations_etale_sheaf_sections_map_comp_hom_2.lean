-- Prove2me | solution 2 for LateralTheory.EtaleFoundations.etale_sheaf_sections_map_comp_hom
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:36:57.373405+00:00
-- url     : https://prove2.me/submissions/ce69347b-7d98-4813-a16e-74aa52d09e00

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_f7.hex_10.Def_Development_EtaleCohomology_TateTwists_EtaleShortComplexExactIffLocallySurjectiveOnKern
import Definitions.hex_a8.hex_a1.Def_Development_EtaleCohomology_TateTwists_EtaleShortComplexExactIffLocallySurjectiveOnKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations
theorem solution {R : Type} [CommRing R] {F G H : Shv R} (φ : F ⟶ G) (ψ : G ⟶ H) {U : Scheme.{0}} (x : Sec F U) :
    Sec.map (φ ≫ ψ) x = Sec.map ψ (Sec.map φ x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

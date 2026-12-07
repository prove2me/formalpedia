-- Prove2me | solution 2 for GlobalTheory.T.exists_monic_simple_root_generating_residue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:44:55.729796+00:00
-- url     : https://prove2.me/submissions/aae02d5e-e7b1-4508-8717-b337dd232190

import Mathlib
import Definitions.hex_aa.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonicSimpleRootGeneratorResidue
import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_7d.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMonicSimpleRootGeneratorResidueStatement
import Theorems.hex_07.hex_73.Thm_GlobalTheory_exists_monic_simple_root_generator_residue
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O R' Ω : Type) [CommRing O] [IsLocalRing O] [CommRing R'] [IsLocalRing R'] [Field Ω] (φ' : O →+* R') (u' : R' →+* Ω), IsEtaleCompletion φ' → ((residue R').comp φ').FormallyUnramified → RingHom.ker u' = maximalIdeal R' → ∃ (G : Polynomial O) (β : Ω), G.Monic ∧ (G.map (u'.comp φ')).eval β = 0 ∧ (G.map (u'.comp φ')).derivative.eval β ≠ 0 ∧ ∀ r : R', ∃ q : Polynomial O, u' r = (q.map (u'.comp φ')).eval β := by
  first | exact @GlobalTheory.exists_monic_simple_root_generator_residue | exact GlobalTheory.exists_monic_simple_root_generator_residue | (intros; apply GlobalTheory.exists_monic_simple_root_generator_residue <;> assumption)
end _root_.GlobalTheory.T

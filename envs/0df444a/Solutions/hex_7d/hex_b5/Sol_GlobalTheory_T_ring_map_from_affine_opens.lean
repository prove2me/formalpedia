-- Prove2me | solution 1 for GlobalTheory.T.ring_map_from_affine_opens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:20:46.511611+00:00
-- url     : https://prove2.me/submissions/be52f00e-3cfc-4c54-97c4-1fcfedae22f4

import Mathlib
import Definitions.hex_42.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenominatorPowerSummable
import Mathlib
import Definitions.hex_56.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfSecAlgTop
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingMapFromAffineOpens
import Theorems.hex_85.hex_c7.Thm_GlobalTheory_AffGlue_existsUnique_ringHom_of_affineOpens


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Z : Scheme.{0}) (R : Type) [CommRing R] (φ : ∀ U : Z.affineOpens, R →+* Γ(Z, U)), (∀ (U V : Z.affineOpens) (h : (U : Z.Opens) ≤ V), (Z.presheaf.map (homOfLE h).op).hom.comp (φ V) = φ U) → ∃! Φ : R →+* Γ(Z, ⊤), ∀ U : Z.affineOpens, (Z.presheaf.map (homOfLE (le_top : (U : Z.Opens) ≤ ⊤)).op).hom.comp Φ = φ U := by
  first | (exact @GlobalTheory.AffGlue.existsUnique_ringHom_of_affineOpens) | (exact GlobalTheory.AffGlue.existsUnique_ringHom_of_affineOpens) | (intros; apply GlobalTheory.AffGlue.existsUnique_ringHom_of_affineOpens  <;> assumption)
end _root_.GlobalTheory.T

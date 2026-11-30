-- Prove2me | solution 1 for LateralTheory.E.LeafExcRingPf.preim_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:30:13.05931+00:00
-- url     : https://prove2.me/submissions/2d763e53-eeae-4747-a45c-8ad730faaf47

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_f3.hex_9d.Def_Development_EtaleCohomology_EtaleSheaves_LeafExcRingPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafExcRingPf
open LateralTheory.E.t_E6Cut
namespace LateralTheory.E.LeafExcRingPf
theorem _root_.solution {B W : Type} [CommRing B] [CommRing W] (α : B →+* W) (I : Ideal B)
    (U : (Spec (CommRingCat.of B)).Opens) (U' : (Spec (CommRingCat.of W)).Opens)
    (hU : IsCompl' I U) (hU' : IsCompl' (I.map α) U') : U' = Spec.map (CommRingCat.ofHom α) ⁻¹ᵁ U := by
  ext x
  change x ∈ U' ↔ (Spec.map (CommRingCat.ofHom α)) x ∈ U
  rw [hU', hU, Ideal.map_le_iff_le_comap]
  rfl
end LateralTheory.E.LeafExcRingPf

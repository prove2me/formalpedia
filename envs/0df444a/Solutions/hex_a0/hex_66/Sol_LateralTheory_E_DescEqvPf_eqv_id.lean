-- Prove2me | solution 1 for LateralTheory.E.DescEqvPf.eqv_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:31:48.66262+00:00
-- url     : https://prove2.me/submissions/1a9a394e-67ee-485a-912e-f4a2888482a1

import Definitions.hex_4a.hex_7d.Def_Development_EtaleCohomology_EtaleSheaves_ClsBiprodEqZero
import Definitions.hex_02.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_LeafCover2Of
import Definitions.hex_f3.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafKunEmptyPf
import Definitions.hex_82.hex_1d.Def_Development_EtaleCohomology_EtaleSheaves_DescEqvPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.DescEqvPf
variable {R : Type} [CommRing R]
namespace LateralTheory.E.DescEqvPf
theorem _root_.solution (E : Spc) (F : Shv R) : Eqv R (𝟙 E) F := fun n =>
  ⟨fun a b h => by rwa [pull_id, pull_id] at h, fun y => ⟨y, pull_id R E F n y⟩⟩
end LateralTheory.E.DescEqvPf

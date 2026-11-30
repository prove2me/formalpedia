-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.StepPf.ev_zsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:59:13.82227+00:00
-- url     : https://prove2.me/submissions/cdb20ace-1d2d-4df7-a9ff-5e79292d9c3b

import Definitions.hex_3a.hex_a4.Def_Development_EtaleCohomology_TateTwists_TensorVanishing
import Definitions.hex_7d.hex_65.Def_Development_EtaleCohomology_TateTwists_StepPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open scoped TensorProduct DirectSum
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.StepPf
open LateralTheory.EtaleFoundations.stairPf
variable {R : Type} [CommRing R] {C J T : Cx R}
namespace LateralTheory.EtaleFoundations.StepPf
theorem _root_.solution {U : Scheme.{0}} {w : ℤ} (c : ℤ) (f : Tens C J U w) (q : Ix w) : (c • f) q = c • f q := rfl
end LateralTheory.EtaleFoundations.StepPf

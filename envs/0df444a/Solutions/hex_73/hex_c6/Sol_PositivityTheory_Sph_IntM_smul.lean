-- Prove2me | solution 1 for PositivityTheory.Sph.IntM.smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:08:10.190129+00:00
-- url     : https://prove2.me/submissions/5462844f-d62e-4b2f-9464-8a4dbef1d710

import Definitions.hex_d0.hex_0f.Def_Development_WeilBound_ThetaLifts_SphericalLattices_HoweInert
import Definitions.hex_8e.hex_34.Def_Development_WeilBound_ThetaLifts_SphericalLattices_ExistsVBallSubset
import Definitions.hex_2d.hex_b5.Def_Development_WeilBound_ThetaLifts_SphericalLattices_ExistsIsUnitAddMul
import Definitions.hex_35.hex_69.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LattEq
import Definitions.hex_b6.hex_e2.Def_Development_WeilBound_ThetaLifts_SphericalLattices_BelowIffRows

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph
open ValuativeRel Matrix
variable {k : Type} [Field k] [ValuativeRel k]
namespace PositivityTheory.Sph
namespace IntM
theorem _root_.solution {m p : Type} {c : k} (hc : c ∈ 𝒪[k]) {Z : Matrix m p k} (h : IntM Z) : IntM (c • Z) :=
  fun i j => mul_mem hc (h i j)
end IntM
end PositivityTheory.Sph

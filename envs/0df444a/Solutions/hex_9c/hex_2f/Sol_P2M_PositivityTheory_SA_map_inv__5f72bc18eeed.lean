-- Prove2me | solution 1 for P2M_PositivityTheory_SA_map_inv__5f72bc18eeed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:17:12.398188+00:00
-- url     : https://prove2.me/submissions/c42f6664-964e-4748-b390-d0fdebab082b

import Definitions.hex_9b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CayleyTransformUnitarySkewInvolutive
import Definitions.hex_f1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryClassRepTrivialAtCm
import Definitions.hex_76.hex_7c.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_UnitaryDensity_Cayley

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SA
open Matrix Filter Topology
namespace PositivityTheory.SA
theorem _root_.solution {K R n : Type} [Field K] [CommRing R] [Fintype n] [DecidableEq n] (ι : K →+* R) {A : Matrix n n K}
    (h : A.det ≠ 0) : (A⁻¹).map ι = (A.map ι)⁻¹ :=
  (inv_eq_right_inv (by rw [← Matrix.map_mul, mul_nonsing_inv _ h.isUnit, Matrix.map_one _ (map_zero ι) (map_one ι)])).symm
end PositivityTheory.SA

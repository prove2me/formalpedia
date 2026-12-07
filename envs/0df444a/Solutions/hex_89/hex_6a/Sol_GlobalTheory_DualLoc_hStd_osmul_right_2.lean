-- Prove2me | solution 2 for GlobalTheory.DualLoc.hStd_osmul_right
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:40:05.85524+00:00
-- url     : https://prove2.me/submissions/c55b674c-17b4-45a7-8bbb-9865f48ae56f

import Mathlib
import Definitions.hex_95.hex_1c.Def_Formalism_LocalToGlobal_Columns_HeckeInertComm
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_85.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PatchAtSelf
import Definitions.hex_1b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalizationHermitianDualEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Formalism.L2.Col GlobalTheory.InertExchange
open Classical
open GlobalTheory GlobalTheory.DualLoc
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
theorem solution (y : Sp E n) (c : 𝓞 E) (z : Sp E n) :
    hStd E n y (c • z) = c • hStd E n y z := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega

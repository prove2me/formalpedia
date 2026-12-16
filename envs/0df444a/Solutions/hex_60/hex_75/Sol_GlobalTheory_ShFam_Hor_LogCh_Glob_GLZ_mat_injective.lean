-- Prove2me | solution 1 for GlobalTheory.ShFam.Hor.LogCh.Glob.GLZ.mat_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:21:41.382366+00:00
-- url     : https://prove2.me/submissions/31bf910c-ab22-422e-97a3-66ef5e9efdd0

import Mathlib
import Definitions.hex_b3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLatBasisZero
import Definitions.hex_dd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanPeriodLatticeComplexSemiAbelianEqTopStatement
import Definitions.hex_3c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGlobalHolomorphicLatticeBasisConvex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Topology
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh GlobalTheory.ShFam.Hor.LogCh.Glob
variable {g r : ℕ}
namespace GlobalTheory.ShFam.Hor.LogCh.Glob
namespace GLZ
theorem _root_.solution : Function.Injective (GLZ.mat : GLZ r → _) := Units.val_injective
end GLZ
end GlobalTheory.ShFam.Hor.LogCh.Glob

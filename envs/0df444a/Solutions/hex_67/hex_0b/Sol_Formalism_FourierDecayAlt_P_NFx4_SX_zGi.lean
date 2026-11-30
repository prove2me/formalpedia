-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.zGi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:33:41.960827+00:00
-- url     : https://prove2.me/submissions/3409145d-3f33-4f1d-aced-6510761a350d

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_a9.hex_7a.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_zeta_mem_functions
import Theorems.hex_30.hex_1e.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_fnmem_Gi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : R.LevelData A r)
namespace Formalism.FourierDecayAlt.P.NFx4.SX
theorem _root_.solution : L.ζ * L.GGi = L.GGi * L.ζ := L.fns_comm _ (zeta_mem_functions L) _ (fnmem_Gi L)
end Formalism.FourierDecayAlt.P.NFx4.SX

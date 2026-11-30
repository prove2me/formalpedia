-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBF.SesqCls.zero_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:01:00.580231+00:00
-- url     : https://prove2.me/submissions/dbaeb73a-cf96-4a0d-b92a-5ac3d18ce9cb

import Definitions.hex_5c.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PrStarFst
import Definitions.hex_1c.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferWordEntriesMem
import Definitions.hex_df.hex_30.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualKernelLemmas
import Definitions.hex_f8.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModuleFormPositivity
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5.HerA
open scoped ComplexConjugate
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {U : Submodule ℂ V} {β : V → V → ℂ}
namespace Formalism.FourierDecayAlt.P.PBF
namespace SesqCls
theorem _root_.solution (hβ : SesqCls U β) {y : V} (hy : y ∈ U) : β 0 y = 0 := by
  have h := hβ.smul_left 0 U.zero_mem y hy 0
  rwa [zero_smul, zero_mul] at h
end SesqCls
end Formalism.FourierDecayAlt.P.PBF

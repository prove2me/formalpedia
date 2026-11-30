-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx7.Rep.pp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T09:42:08.168939+00:00
-- url     : https://prove2.me/submissions/a028de54-0fb2-4fa2-9a71-129603a20deb

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_33.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmHalfIntegralGeneratorMemAlgebraicClosure
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_31.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RttUpperRelationsFromDescent
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_e2.hex_44.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_ev
import Theorems.hex_58.hex_f8.Thm_Formalism_FourierDecayAlt_P_Qx7_ev_sc_add
import Theorems.hex_c5.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx7_isOpen_omX
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_15.hex_aa.Thm_Formalism_QuantumDeterminants_WRPres_isOpen_omX
import Theorems.hex_c0.hex_21.Thm_Formalism_QuantumDeterminants_WirtingerDerivatives_isOpen_omX


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.YangianSpanCharacter.T
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx7
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable (β : ℂ) (n : ℤ) (l : Fin r)
variable {β n l}
namespace Formalism.FourierDecayAlt.P.Qx7
namespace Rep
theorem _root_.solution {G : Set (Mx k r)} {Φ : Fn k r E} {L : List (Term k r E)} (h : Rep β n l G Φ L) (Y : ℂ) :
    Rep β n l G (crd (fun f => Y • f + pOp l f) Φ) (sc (fun s _ => Y + (β + n - s)) L) := by
  intro c hc g hg
  have hev : (fun c' => Φ c' g) =ᶠ[nhds c] fun c' => ev β n l L c' g := by
    filter_upwards [(isOpen_omX r).mem_nhds hc] with x hx using h x hx g hg
  have h1 := (((WD_ev β n l L g (hc l)).congr l hev).pOp l hc).1
  show (Y • (fun c' => Φ c' g) + pOp l (fun c' => Φ c' g)) c = _
  rw [Pi.add_apply, Pi.smul_apply, h1, h c hc g hg]
  exact (ev_sc_add β n l Y (fun s _ => β + n - s) L c g).symm
end Rep
end Formalism.FourierDecayAlt.P.Qx7

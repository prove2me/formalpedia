-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PTieH.arel_Vw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:38:03.519195+00:00
-- url     : https://prove2.me/submissions/63be96f1-ac6f-4d21-9585-317473cde788

import Definitions.hex_66.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelTransport
import Definitions.hex_68.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermMulVecMulVec
import Definitions.hex_3e.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtieLevTransportHerOf
import Theorems.hex_ea.hex_e8.Thm_Formalism_FourierDecayAlt_P_PTieH_arel_UUiw
import Theorems.hex_e8.hex_4b.Thm_Formalism_FourierDecayAlt_P_PBH_arel_io
import Theorems.hex_3b.hex_5c.Thm_Formalism_FourierDecayAlt_P_PBH_arel_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ENNReal NNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PTieH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P.PBH Formalism.FourierDecayAlt.P.PTieB Formalism.FourierDecayAlt.P.PTieL
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {T : V →ₗ[ℂ] V'}
  {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.PTieH
theorem _root_.solution {f : Pr V} {f' : Pr V'} (hf : Rel T f f') (s : ℂ) (w : List (Wd.Letter ℂ S)) :
    ARel T (Wd.Vw f s w) (Wd.Vw f' s w) := by
  unfold Wd.Vw
  exact arel_mul (arel_io hf) (arel_UUiw s w)
end Formalism.FourierDecayAlt.P.PTieH

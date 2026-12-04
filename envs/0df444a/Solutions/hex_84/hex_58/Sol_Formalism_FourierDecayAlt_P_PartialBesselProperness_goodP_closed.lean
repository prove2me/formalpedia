-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PartialBesselProperness.goodP_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:05:20.324843+00:00
-- url     : https://prove2.me/submissions/17860b16-dd70-492a-8270-537994d9114e

import Definitions.hex_44.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbWords
import Definitions.hex_4a.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniNormalizedTower
import Definitions.hex_af.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RdVZeroOfVanish
import Theorems.hex_ed.hex_85.Thm_Formalism_FourierDecayAlt_P_B6_isClosed_Nset
import Theorems.hex_c2.hex_34.Thm_Formalism_FourierDecayAlt_P_B6_isClosed_UWset
import Theorems.hex_67.hex_9e.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PartialBesselProperness
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k p ρ n : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.PartialBesselProperness
theorem _root_.solution (Bj : B.RealPlaceData k ρ Wp Wq) : IsClosed {x : PBQ.XP k p ρ | PBQ.GoodP Bj x} := by
  have h1 : Continuous (fun x : PBQ.XP k p ρ => (Matrix.of x.1.1 : B.Mat k ρ)) := continuous_fst.fst
  have h2 : Continuous (fun x : PBQ.XP k p ρ => (Matrix.of x.1.2 : B.Mat k ρ)) := continuous_fst.snd
  exact ((Formalism.FourierDecayAlt.P.B6.isClosed_UWset k ρ Bj.z).preimage h1).inter ((Formalism.FourierDecayAlt.P.B6.isClosed_Nset k ρ).preimage h2)
end Formalism.FourierDecayAlt.P.PartialBesselProperness

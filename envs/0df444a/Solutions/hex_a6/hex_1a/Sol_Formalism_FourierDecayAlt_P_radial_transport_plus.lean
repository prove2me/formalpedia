-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.radial_transport_plus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T14:41:34.049805+00:00
-- url     : https://prove2.me/submissions/f128d383-ff3a-4d5c-a14b-5f6a3201edd3

import Definitions.hex_fa.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Tower
import Definitions.hex_d8.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialTransportPlus
import Theorems.hex_f5.hex_b1.Thm_Formalism_FourierDecayAlt_P_PBH_ph_cast
import Theorems.hex_54.hex_70.Thm_Formalism_FourierDecayAlt_P_PBH_levTower_bs_z_eq_castV_liftVec
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_95.hex_53.Thm_P2M_Formalism_FourierDecayAlt_P_PBH_levTower_bs_z__eq_castV_liftVec_9e54552ddca7
import Theorems.hex_60.hex_f9.Thm_P2M_Formalism_FourierDecayAlt_P_PBH_tower___52cdab05bb0d
import Theorems.hex_07.hex_de.Thm_P2M_Formalism_FourierDecayAlt_P_PBH_tower____5a48bb0890f9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.PBH
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.P.PBH.RadTransportPl := by
  intro Wp Wq _ _ _ _ _ _ P p j hj X μ L st Xs μs Ls sts hD hZ hDs hZs t ht
  exact ph_cast (n := P.r - j) (ρ := P.r - (j + 1)) (by omega)
    (levTower_bs_z_eq_castV_liftVec p.T j hj) (levTower_bs_z'_eq_castV_liftVec p.T j hj) hDs.1.2.1 hDs.1.2.2.1
    (tower_π p.T j hj) (tower_π' p.T j hj) X Xs L st Ls sts _ μ μs
    hD.2.2.1 hDs.2.2.1 hD.2.2.2.1 (fun Y => (hDs.2.2.2.1 Y).trans rfl) hD.2.1 hDs.2.1 hZ.2 hZs.2 t ht
end Formalism.FourierDecayAlt.P

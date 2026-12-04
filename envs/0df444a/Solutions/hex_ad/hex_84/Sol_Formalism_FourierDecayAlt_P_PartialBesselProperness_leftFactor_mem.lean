-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PartialBesselProperness.leftFactor_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:18:00.882917+00:00
-- url     : https://prove2.me/submissions/0789ff91-1781-40a4-8ede-16e427e9cd55

import Definitions.hex_44.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbWords
import Definitions.hex_4a.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniNormalizedTower
import Definitions.hex_af.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RdVZeroOfVanish
import Theorems.hex_d6.hex_83.Thm_Formalism_FourierDecayAlt_P_PartialBesselProperness_isLowerUni_one
import Theorems.hex_81.hex_c5.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_left_factor_mem
import Theorems.hex_cc.hex_c9.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_z_mem
import Theorems.hex_08.hex_bb.Thm_Formalism_FourierDecayAlt_P_MAx3_F_z_mem
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_a8.hex_04.Thm_Formalism_FourierDecayAlt_P_PBG_one_mem_Sset
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_33.hex_d1.Thm_P2M_Formalism_FourierDecayAlt_P_PBH_muP_one__5a284327ed9f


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
theorem _root_.solution (Bj : B.RealPlaceData k ρ Wp Wq) (x : PBQ.XP k p ρ) :
    PBQ.sP Bj x ∈ Sset k (p + ρ) (liftVec k p ρ Bj.z) := by
  by_cases hx : PBQ.GoodP Bj x
  · rw [PBQ.sP, if_pos hx]
    have h := Formalism.FourierDecayAlt.P.LeftFubiniLemmas.left_factor_mem k p ρ Bj.z (-x.2) 1 (Matrix.of x.1.1) (Matrix.of x.1.2) Bj.z_mem
      isLowerUni_one hx.1 hx.2
    rwa [Matrix.conjTranspose_one, inv_one, Formalism.FourierDecayAlt.P.PBH.muP_one', Matrix.mul_one] at h
  · rw [PBQ.sP, if_neg hx]
    exact Formalism.FourierDecayAlt.P.PBG.one_mem_Sset k (p + ρ) _
end Formalism.FourierDecayAlt.P.PartialBesselProperness

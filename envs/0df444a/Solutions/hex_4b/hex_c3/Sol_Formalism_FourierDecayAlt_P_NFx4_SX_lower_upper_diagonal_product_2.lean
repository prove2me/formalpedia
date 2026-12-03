-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NFx4.SX.lower_upper_diagonal_product
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:04:09.014451+00:00
-- url     : https://prove2.me/submissions/771308e4-0d1c-44c2-a943-651ff0e4d617

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_c9.hex_26.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_kappa_commute_lowering_data
import Theorems.hex_bb.hex_85.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_kc_GG
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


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
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable {d : Q.NFData P A} (hd : Hyp d)
include hd
namespace Formalism.FourierDecayAlt.P.NFx4.SX
theorem _root_.solution (u v : ℂ) : d.L.GG * d.x v * d.L.l0 v * (d.L.GG * d.x u * d.L.m0 u) =
    d.x v * d.x u * (d.L.GG * d.L.l0 v * d.L.GG * d.L.m0 u) := by
  have c1 := (kc_GG hd (fun ρ => M.xC P ρ v)).eq
  have c2 := ((kappa_commute_lowering_data hd (fun ρ => M.xC P ρ u) v).mul_right (kc_GG hd (fun ρ => M.xC P ρ u))).eq
  have c3 := (kc_GG hd (fun ρ => M.xC P ρ u)).eq
  unfold Q.NFData.x at *
  calc d.L.GG * d.κ (fun ρ => M.xC P ρ v) * d.L.l0 v * (d.L.GG * d.κ (fun ρ => M.xC P ρ u) * d.L.m0 u)
      = (d.L.GG * d.κ (fun ρ => M.xC P ρ v)) * ((d.L.l0 v * d.L.GG) * d.κ (fun ρ => M.xC P ρ u)) * d.L.m0 u := by
        simp only [mul_assoc]
    _ = (d.κ (fun ρ => M.xC P ρ v) * d.L.GG) * (d.κ (fun ρ => M.xC P ρ u) * (d.L.l0 v * d.L.GG)) * d.L.m0 u := by
        rw [c1, c2]
    _ = d.κ (fun ρ => M.xC P ρ v) * (d.L.GG * d.κ (fun ρ => M.xC P ρ u)) * (d.L.l0 v * d.L.GG) * d.L.m0 u := by
        simp only [mul_assoc]
    _ = d.κ (fun ρ => M.xC P ρ v) * (d.κ (fun ρ => M.xC P ρ u) * d.L.GG) * (d.L.l0 v * d.L.GG) * d.L.m0 u := by
        rw [c3]
    _ = _ := by simp only [mul_assoc]
end Formalism.FourierDecayAlt.P.NFx4.SX

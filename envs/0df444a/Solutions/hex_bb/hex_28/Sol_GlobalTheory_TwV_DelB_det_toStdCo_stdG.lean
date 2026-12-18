-- Prove2me | solution 1 for GlobalTheory.TwV.DelB.det_toStdCo_stdG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-17T23:30:00.861491+00:00
-- url     : https://prove2.me/submissions/6a5b6743-870a-4549-bc6e-66e31fc0f3b7

import Definitions.hex_b3.hex_55.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Reframe
import Definitions.hex_3e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSpBot
import Definitions.hex_aa.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RationalIsometryOrthonormalMatrixUnitary
import Definitions.hex_ba.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DetRationalUnitaryOrthonormalChangeMatrices
import Theorems.hex_ad.hex_b5.Thm_GlobalTheory_TwV_DelB_toStdCo_stdG_eq
import Theorems.hex_cc.hex_2b.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_val_mul
import Theorems.hex_79.hex_49.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_val_one
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_c0.hex_aa.Thm_Formalism_L2_G_stdG
import Theorems.hex_c7.hex_f3.Thm_Formalism_MainNotions_PairMembershipBlocks_val_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.KerInert.SecondKernelSeries Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian GlobalTheory.TwU GlobalTheory.TwV GlobalTheory.TwV.DelB TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.DelB
open Matrix
variable {E : Type} [Field E] {N : ℕ}
namespace GlobalTheory.TwV.DelB
theorem _root_.solution (σ : E →+* E) (G : Matrix (Fin N) (Fin N) E) (co γ : GL (Fin N) E) :
    (LinearMap.toMatrix' ((toStdCo σ G co).trans (stdG σ G γ)).toLinearMap).det =
      γ.1.det * (LinearMap.toMatrix' ((toStdCo σ G co).trans (stdG σ G 1)).toLinearMap).det := by
  rw [toStdCo_stdG_eq, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', Matrix.det_mul, Matrix.det_mul,
    Matrix.det_mul]
  have h : (co.1).det * ((co⁻¹ : GL (Fin N) E).1).det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  calc _ = γ.1.det * ((co.1).det * ((co⁻¹ : GL (Fin N) E).1).det) *
        (LinearMap.toMatrix' ((toStdCo σ G co).trans (stdG σ G 1)).toLinearMap).det := by ring
    _ = _ := by rw [h, mul_one]
end GlobalTheory.TwV.DelB

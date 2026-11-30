-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBM.conj_muP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:19:56.582633+00:00
-- url     : https://prove2.me/submissions/d604be6b-6ecb-4c95-82ff-ed672bb6c000

import Definitions.hex_79.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerCoordinateProd
import Definitions.hex_70.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MulVecBvecApply
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
import Definitions.hex_06.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RearrSymm
import Definitions.hex_68.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellDiagonalMap
import Definitions.hex_76.hex_ab.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlkUUMapMuPRn
import Theorems.hex_e7.hex_b7.Thm_Formalism_FourierDecayAlt_P_PBM_mMap_mul_mMap
import Theorems.hex_f1.hex_f0.Thm_Formalism_FourierDecayAlt_P_BigCellDiagonalMap_leviElement_mul_mMap
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_df.hex_a2.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mul
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_c8.hex_9c.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_mul
import Theorems.hex_61.hex_1d.Thm_Formalism_FourierDecayAlt_P_PBM_mMap_inv
import Theorems.hex_42.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx5_Rep_mul
import Theorems.hex_35.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_mul
import Theorems.hex_3b.hex_f0.Thm_Formalism_FourierDecayAlt_P_Qx7_LD_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.PBM
theorem _root_.solution (Z : Matrix (Fin r) (Fin r) ℂ) (hZ : IsUnit Z.det) (γ0 : B.Mat k 0) (hγ0 : IsUnit γ0.det)
    (Q : Matrix (Fin r) (Fin r) ℂ) (hQ : IsUnit Q.det) :
    (U.mMap k r 0 Z γ0)⁻¹ * U.muP k r 0 Q * U.mMap k r 0 Z γ0 = U.muP k r 0 (Z⁻¹ * (Qᴴ)⁻¹ * Z) := by
  have hQH : IsUnit (Qᴴ)⁻¹.det := by
    rw [Matrix.det_nonsing_inv, Matrix.det_conjTranspose]; exact (hQ.star).ringInverse
  rw [mMap_inv Z γ0 hZ hγ0, Matrix.mul_assoc, BigCellDiagonalMap.leviElement_mul_mMap _ _ _ hQ,
    mMap_mul_mMap Z _ hZ (by rw [Matrix.det_mul]; exact hQH.mul hZ) γ0 hγ0, Matrix.mul_assoc]
end Formalism.FourierDecayAlt.P.PBM

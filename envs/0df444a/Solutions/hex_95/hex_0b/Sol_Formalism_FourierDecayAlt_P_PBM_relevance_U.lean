-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBM.relevance_U
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:03:29.188165+00:00
-- url     : https://prove2.me/submissions/a9d8bd77-c3bb-4e20-87a2-be02ac36ab31

import Definitions.hex_79.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerCoordinateProd
import Definitions.hex_70.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MulVecBvecApply
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
import Definitions.hex_06.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RearrSymm
import Definitions.hex_68.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellDiagonalMap
import Definitions.hex_76.hex_ab.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlkUUMapMuPRn
import Theorems.hex_48.hex_d6.Thm_Formalism_FourierDecayAlt_P_PBM_psi_muP
import Theorems.hex_95.hex_5a.Thm_Formalism_FourierDecayAlt_P_PBM_conj_muP
import Theorems.hex_c9.hex_54.Thm_Formalism_FourierDecayAlt_P_BigCellDiagonalMap_leviElement_nset
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_5f.hex_7e.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_det_UT
import Theorems.hex_9f.hex_3f.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_det_UT
import Theorems.hex_e9.hex_c5.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_UC_det_UT
import Theorems.hex_6f.hex_cf.Thm_PI_StabPairsW_det_UT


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
theorem _root_.solution {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] (S : B.RealPlaceData k r Wp Wq) (Z : Matrix (Fin r) (Fin r) ℂ) (hZ : IsUnit Z.det)
    (γ0 : B.Mat k 0) (hγ0 : IsUnit γ0.det) (hrel : C6.IsRelevant S (U.mMap k r 0 Z γ0))
    (Q : Matrix (Fin r) (Fin r) ℂ) (hQ : Q ∈ C2.UTset r) (hQ' : Z⁻¹ * (Qᴴ)⁻¹ * Z ∈ C2.UTset r) :
    C2.psiC cStd (C2.simpleUp Q) = C2.psiC cStd (C2.simpleUp (Z⁻¹ * (Qᴴ)⁻¹ * Z)) := by
  have uQ : IsUnit Q.det := by rw [StabilizerDisintegration.UC.det_UT hQ]; exact isUnit_one
  have hN : ∀ A : Matrix (Fin r) (Fin r) ℂ, A ∈ C2.UTset r → U.muP k r 0 A ∈ Formalism.QuantumDeterminants.Nset k (r + 0) :=
    fun A hA => BigCellDiagonalMap.leviElement_nset A ⟨fun i j hij => hA.1 i j hij, hA.2⟩
  have hρ : U.muP k r 0 Q ∈ C6.Rset (U.mMap k r 0 Z γ0) := by
    refine ⟨hN Q hQ, ?_⟩
    rw [conj_muP Z hZ γ0 hγ0 Q uQ]; exact hN _ hQ'
  have h := hrel.2 _ hρ
  rw [conj_muP Z hZ γ0 hγ0 Q uQ, psi_muP S.z S.z_mem, psi_muP S.z' S.z'_mem] at h
  exact h
end Formalism.FourierDecayAlt.P.PBM

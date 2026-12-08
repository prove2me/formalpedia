-- Prove2me | solution 1 for GlobalTheory.StdUnn.DiagDeriv.isLineAt_extX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T00:40:56.155909+00:00
-- url     : https://prove2.me/submissions/12c79211-3e80-4c5a-8c5b-5507a6d5f645

import Definitions.hex_c3.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HalfData
import Definitions.hex_96.hex_4e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitaryConvergent_6cdf70ad939a5ece
import Definitions.hex_61.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergOperatorThetaFunctionalMixedSourceMode
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_de.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ComplexEmbeddingHermitianQuadrupleSum
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_c0.hex_60.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsThetaFam
import Definitions.hex_0c.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergDerivativeDiagonalHalfEqSchrodingerDer
import Theorems.hex_96.hex_26.Thm_GlobalTheory_StdUnn_DiagDeriv_compAt_mul_rat
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ComplexConjugate TensorProduct ContDiff
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.Core.Rk.SWLaw GlobalTheory.Core.Rk.SW GlobalTheory.StdUnn
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (RealMat IsFockVec)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (swSec sZero)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.StdUnn GlobalTheory.StdUnn.DiagDeriv
variable {D : D7}
namespace GlobalTheory.StdUnn.DiagDeriv
theorem _root_.solution (θ : InfFam D) (hθ : IsInfFam θ) (A B : HSp D) (τ : D.what₂.Tau)
    (X : Matrix (Fin B.rank) (Fin A.rank) ℂ) (L : ℝ →+ Mx D B.rank A.rank) (hL : IsLineAt θ τ X L) :
    IsLineAt θ τ (X * (dblDec A).qX.map (tauE D τ)) (((dblDec A).extX B).comp L) := by
  refine ⟨(continuous_id.matrix_mul continuous_const).comp hL.1, fun t => ?_, fun t τ' => ?_⟩
  · show ((L t) * (dblDec A).pX).map (finPart D) = 0
    rw [Matrix.map_mul, hL.2.1 t, Matrix.zero_mul]
  · show compAt θ τ' (L t * rat (dblDec A).qX) = _
    rw [compAt_mul_rat θ hθ, hL.2.2 t τ']
    split_ifs with h
    · subst h; rw [Matrix.smul_mul]
    · rw [Matrix.zero_mul]
end GlobalTheory.StdUnn.DiagDeriv

-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TorusCh.HeightBound.det_compress
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:05:39.136219+00:00
-- url     : https://prove2.me/submissions/cf5287c7-48ec-4781-84a2-fd18baa80672

import Mathlib
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_ad.hex_42.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsFactor
import Definitions.hex_34.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEpsilonCentralizerBound
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 GlobalTheory.CompanionTheory.TorusCh
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusCh GlobalTheory.CompanionTheory.TorusCh.HeightBound
variable {K : Type} [Field K] {n r : ℕ}
variable {R : Type*} [CommRing R] [Algebra K R]
variable {v : Fin n → K} {h : Fin n → K[X]} {γ e : Matrix (Fin n) (Fin n) K}
variable {M : Matrix (Fin n) (Fin r) K} {N : Matrix (Fin r) (Fin n) K}
namespace GlobalTheory.CompanionTheory.TorusCh.HeightBound
theorem _root_.solution (hNM : N * M = 1) (hMN : M * N = e) (A : Matrix (Fin n) (Fin n) R) :
    (N.map (algebraMap K R) * A * M.map (algebraMap K R)).det =
      (1 + e.map (algebraMap K R) * (A - 1)).det := by
  have hMNR : M.map (algebraMap K R) * N.map (algebraMap K R) = e.map (algebraMap K R) := by
    rw [← hMN, Matrix.map_mul]
  have hNMR : N.map (algebraMap K R) * M.map (algebraMap K R) = 1 := by
    rw [← Matrix.map_mul, hNM, Matrix.map_one _ (map_zero _) (map_one _)]
  have h1 : e.map (algebraMap K R) * (A - 1) =
      M.map (algebraMap K R) * (N.map (algebraMap K R) * (A - 1)) := by
    rw [← hMNR, Matrix.mul_assoc]
  have h2 : N.map (algebraMap K R) * (A - 1) * M.map (algebraMap K R) =
      N.map (algebraMap K R) * A * M.map (algebraMap K R) - 1 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hNMR]
  rw [h1, Matrix.det_one_add_mul_comm, h2, add_sub_cancel]
end GlobalTheory.CompanionTheory.TorusCh.HeightBound

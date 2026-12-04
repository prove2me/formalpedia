-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PairMult.COU.sg_erase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T03:19:44.425958+00:00
-- url     : https://prove2.me/submissions/2d0773e6-eb62-4368-8351-aa195e57ed6a

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_85.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SgMulSelf
import Definitions.hex_55.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnnEqZeroOfDegreeZero
import Theorems.hex_ac.hex_b5.Thm_GlobalTheory_CompanionTheory_PairMult_COU_tw_mul_self
import Theorems.hex_d8.hex_90.Thm_GlobalTheory_CompanionTheory_PairMult_COU_sg_insert
import Theorems.hex_63.hex_7d.Thm_CompanionTheory_D_LK_Car_sg_insert
import Theorems.hex_4c.hex_6e.Thm_CompanionTheory_D_LK_Car_tw_mul_self
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_9a.hex_14.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_cp_jacobi
import Theorems.hex_f4.hex_d3.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_d_sq
import Theorems.hex_c5.hex_e6.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_sg_insert
import Theorems.hex_a1.hex_3e.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_sum_cp
import Theorems.hex_61.hex_24.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_tw_mul_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.COU
open GlobalTheory.CompanionTheory.PairMult
open GlobalTheory.CompanionTheory.RealMult (cp)
open GlobalTheory.CompanionTheory.RealMult.BdSqProof (d_sq sum_cp cp_jacobi)
open CompanionTheory.D.LK (Pos key)
open Formalism.REAL (GlRel)
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.PairMult.COU
theorem _root_.solution (i : Lt n) {j : Lt n} {A : Finset (Lt n)} (h : j ∈ A) :
    sgL i (A.erase j) = tw i j * sgL i A := by
  have h1 := sg_insert i (Finset.notMem_erase j A)
  rw [Finset.insert_erase h] at h1
  rw [h1, ← mul_assoc, tw_mul_self, one_mul]
end GlobalTheory.CompanionTheory.PairMult.COU

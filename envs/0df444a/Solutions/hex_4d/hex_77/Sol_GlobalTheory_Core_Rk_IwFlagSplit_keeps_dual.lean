-- Prove2me | solution 1 for GlobalTheory.Core.Rk.IwFlagSplit.keeps_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T20:56:25.029911+00:00
-- url     : https://prove2.me/submissions/1e1758bc-7f07-4573-ade7-c9b715a878de

import Mathlib
import Definitions.hex_eb.hex_49.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PrinInf
import Definitions.hex_c0.hex_60.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsThetaFam
import Definitions.hex_be.hex_8f.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SkewGramHalfModule
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_c5.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwasawaBlockTriangular
import Definitions.hex_f2.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaIsotropicStabiliserSplitPlace
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.IwFlagSplit
variable {A R : Type} [CommRing A] [CommRing R] {n ρ s : Type} [Fintype n] [Fintype ρ] [Fintype s] [DecidableEq n]
  [DecidableEq ρ] [DecidableEq s]
omit [DecidableEq s] [Fintype s]
namespace GlobalTheory.Core.Rk.IwFlagSplit
theorem _root_.solution {G x x' : Matrix n n A} {e f : Matrix n ρ A} {c : Matrix ρ ρ A} {xi Gi : Matrix n n A}
    (hx : x * xi = 1) (hG : G * Gi = 1) (h : x'.transpose * G * x = G) (hf : e.transpose * G * f = 1)
    (hc : e.transpose * G * x = c * (e.transpose * G)) : ∃ a : Matrix ρ ρ A, x' * e = e * a := by
  have h1 : e.transpose * G = c * (e.transpose * G * xi) := by
    rw [← Matrix.mul_assoc, ← hc, Matrix.mul_assoc _ x, hx, Matrix.mul_one]
  have h2 : c * (e.transpose * G * xi * f) = 1 := by rw [← Matrix.mul_assoc, ← h1, hf]
  have h3 := mul_eq_one_comm.1 h2
  generalize e.transpose * G * xi * f = c' at h3
  have h4 : e.transpose * G * xi = c' * (e.transpose * G) := by
    rw [h1, ← Matrix.mul_assoc c', h3, Matrix.one_mul, ← h1]
  have h5 : x'.transpose * G = G * xi := by
    conv_rhs => rw [← h, Matrix.mul_assoc, hx, Matrix.mul_one]
  refine ⟨c'.transpose, Matrix.transpose_injective ?_⟩
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    ← Matrix.mul_one (e.transpose * _), ← hG, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ G, h5, ← Matrix.mul_assoc, h4,
    Matrix.mul_assoc, Matrix.mul_assoc, hG, Matrix.mul_one]
end GlobalTheory.Core.Rk.IwFlagSplit

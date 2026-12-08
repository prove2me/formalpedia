-- Prove2me | solution 1 for GlobalTheory.FreeOnDomain.exists_conj_first_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T01:11:46.805601+00:00
-- url     : https://prove2.me/submissions/8a02f3b8-8139-435b-92a0-2d13c00a657d

import Mathlib
import Definitions.hex_c4.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBlockOrderedSumEquivTrueIndex
import Definitions.hex_52.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtOfFrameEqOfPointEq
import Definitions.hex_be.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDetNeZeroFirstCol
import Definitions.hex_7a.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DomainPointStabilizerTrivial
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_08.hex_c1.Thm_GlobalTheory_FirstColumnConjugation_exists_conj_first_col_zero
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField MeasureTheory Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.HodgeDomain GlobalTheory.TrueCx GlobalTheory.FlagFibre
open scoped ComplexOrder ENNReal
open GlobalTheory GlobalTheory.FreeOnDomain
namespace GlobalTheory.FreeOnDomain
theorem _root_.solution {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ∃ P B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, P.det ≠ 0 ∧ (∀ a : Fin n, B a.succ 0 = 0) ∧ A * P = P * B := by
  first
  | exact @_root_.GlobalTheory.FirstColumnConjugation.exists_conj_first_col_zero
  | exact _root_.GlobalTheory.FirstColumnConjugation.exists_conj_first_col_zero
  | (apply _root_.GlobalTheory.FirstColumnConjugation.exists_conj_first_col_zero <;> assumption)
  | (intros; apply _root_.GlobalTheory.FirstColumnConjugation.exists_conj_first_col_zero <;> assumption)
  | (intros; apply @_root_.GlobalTheory.FirstColumnConjugation.exists_conj_first_col_zero <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.FirstColumnConjugation.exists_conj_first_col_zero ..)
end GlobalTheory.FreeOnDomain

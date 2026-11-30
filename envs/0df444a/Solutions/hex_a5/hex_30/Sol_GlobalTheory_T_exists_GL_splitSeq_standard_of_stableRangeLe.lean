-- Prove2me | solution 1 for GlobalTheory.T.exists_GL_splitSeq_standard_of_stableRangeLe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:41:57.278953+00:00
-- url     : https://prove2.me/submissions/24b1ea44-fa0a-4ab0-b454-a5223afad1ee

import Mathlib
import Definitions.hex_48.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SubClosed
import Definitions.hex_07.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_StabDirectedSystem
import Definitions.hex_06.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExistsGLMovingUnimodularPairToLastBasis
import Definitions.hex_74.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExistsGLSplitSeqStandardOfStableRangeLe
import Theorems.hex_17.hex_ad.Thm_GlobalTheory_SplitStd_extLast_mulVec_single_last
import Theorems.hex_e7.hex_2c.Thm_GlobalTheory_SplitStd_single_last_vecMul_extLast
import Theorems.hex_2f.hex_65.Thm_GlobalTheory_SplitStd_extLast_mulVec
import Theorems.hex_02.hex_75.Thm_GlobalTheory_SplitStd_vecMul_extLast
import Theorems.hex_d9.hex_d6.Thm_GlobalTheory_SplitStd_dot_conj
import Theorems.hex_b5.hex_b4.Thm_GlobalTheory_SplitStd_core
import Theorems.hex_b9.hex_8c.Thm_GlobalTheory_SplitStd_pGL_mulVec
import Theorems.hex_c5.hex_00.Thm_GlobalTheory_SplitStd_vecMul_pGL_inv
import Theorems.hex_c5.hex_56.Thm_GlobalTheory_SplitStd_exists_perm
import Theorems.hex_31.hex_35.Thm_GlobalTheory_splitSeq_to_standard

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix UpperTheory.V.KL
open GlobalTheory.SeqCx Matrix UpperTheory.V.KL
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (s : ℕ), StableRangeLe R s → ∀ (n : ℕ) (l : List ((Fin n → R) × (Fin n → R))), l ∈ splitSeq R n → l.length + s ≤ n → ∀ ι : Fin l.length → Fin n, Function.Injective ι → ∃ g : GL (Fin n) R, ∀ j : Fin l.length, (g : Matrix (Fin n) (Fin n) R) *ᵥ (l.get j).1 = Pi.single (ι j) 1 ∧ (l.get j).2 ᵥ* ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = Pi.single (ι j) 1 := by
  first
  | exact @GlobalTheory.splitSeq_to_standard
  | exact @GlobalTheory.SplitStd.exists_perm
  | exact @GlobalTheory.SplitStd.vecMul_pGL_inv
  | exact @GlobalTheory.SplitStd.pGL_mulVec
  | exact @GlobalTheory.SplitStd.pmat_mul_symm
  | exact @GlobalTheory.SplitStd.core
  | exact @GlobalTheory.SplitStd.dot_conj
  | exact @GlobalTheory.SplitStd.vecMul_extLast
  | exact @GlobalTheory.SplitStd.extLast_mulVec
  | exact @GlobalTheory.SplitStd.single_last_vecMul_extLast
  | exact @GlobalTheory.SplitStd.extLast_mulVec_single_last
end _root_.GlobalTheory.T

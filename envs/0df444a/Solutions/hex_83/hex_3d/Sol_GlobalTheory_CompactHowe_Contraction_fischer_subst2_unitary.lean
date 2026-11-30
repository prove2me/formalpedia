-- Prove2me | solution 1 for GlobalTheory.CompactHowe.Contraction.fischer_subst2_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:40:32.222048+00:00
-- url     : https://prove2.me/submissions/896129c2-434a-46cf-9b3d-798a3f1d009f

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d3.hex_1d.Def_ReciprocityTheory_DualLattices_FischerSelfNeZero
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_e1.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetTwistedConjugateIsKTypeOfReversedStatement
import Definitions.hex_0e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjugateUnitaryKTypeSameWeightStatement
import Definitions.hex_d9.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTensorTypesIntertwinerMatrixPolynomialsStatement
import Definitions.hex_c4.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalHoweContractionCompactUnitary
import Theorems.hex_1f.hex_03.Thm_GlobalTheory_CompactHowe_Contraction_mem_iff
import Theorems.hex_78.hex_ff.Thm_GlobalTheory_CompactHowe_Contraction_fischer_subst2
import Theorems.hex_d5.hex_b2.Thm_GlobalTheory_CompactHowe_subst2_mul
import Theorems.hex_3f.hex_2c.Thm_GlobalTheory_CompactHowe_subst2_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S Matrix GlobalTheory.CompactHowe
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompactHowe GlobalTheory.CompactHowe.Contraction
open MvPolynomial ReciprocityTheory.PGsh
variable {N n : ℕ}
namespace GlobalTheory.CompactHowe.Contraction
theorem _root_.solution {h : Matrix (Fin N) (Fin N) ℂ} {g : Matrix (Fin n) (Fin n) ℂ}
    (hh : h ∈ UJset (allPos N)) (hg : g ∈ UJset (allPos n)) (P Q : MvPolynomial (Fin N × Fin n) ℂ) :
    fischer (subst2 h g P) (subst2 h g Q) = fischer P Q := by
  rw [fischer_subst2, subst2_mul, (mem_iff h).1 hh, (mem_iff g).1 hg, subst2_one]
end GlobalTheory.CompactHowe.Contraction

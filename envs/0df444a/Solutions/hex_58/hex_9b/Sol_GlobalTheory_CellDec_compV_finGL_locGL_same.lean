-- Prove2me | solution 1 for GlobalTheory.CellDec.compV_finGL_locGL_same
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:50:18.800489+00:00
-- url     : https://prove2.me/submissions/545a3871-7bdb-40ad-85a8-e80c2c4f60cc

import Mathlib
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Definitions.hex_a8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IwasawaCellDecomposition
import Definitions.hex_16.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDEqSumOfAgree
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_25.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyDefiniteUnitaryLocalPointMemMaxCompact
import Definitions.hex_f6.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicIwasawaDecompositionOffFinset
import Theorems.hex_45.hex_1a.Thm_GlobalTheory_CellDec_compV_finGL
import Theorems.hex_bc.hex_d4.Thm_GlobalTheory_CuspRep_pLoc_locGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.CuspRep MeasureTheory
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CellDec
open Filter
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
namespace GlobalTheory.CellDec
theorem _root_.solution (v : HeightOneSpectrum (𝓞 E)) (y : GL (Fin n) (v.adicCompletion E)) :
    compV E n v (finGL E n (locGL E n v y)) = y := by
  rw [compV_finGL, pLoc_locGL]
end GlobalTheory.CellDec

-- Prove2me | solution 1 for GlobalTheory.NL.CmpCris.mem_latSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T17:29:06.397802+00:00
-- url     : https://prove2.me/submissions/5b7fcdcf-1e26-4d82-9848-6e3b846fc3da

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_05.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLevelExpansionAtRootOfUnity
import Definitions.hex_f7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineFrobeniusBijOnLettersDirectSumStatement
import Definitions.hex_bf.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionBasisDivisibilityStatement
import Definitions.hex_4e.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeEqStdPowerSeriesAtZeroStatement
import Definitions.hex_f6.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_WachCrystallineComparison
import Definitions.hex_d5.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CmpIsoOfExpansions
import Theorems.hex_fd.hex_a4.Thm_GlobalTheory_NL_CmpCris_conv_one
import Theorems.hex_95.hex_d4.Thm_GlobalTheory_NL_FullDown_conv_one
import Theorems.hex_49.hex_ed.Thm_GlobalTheory_NL_Model_conv_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.CmpCris
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {LL M : Type} [Field LL] [AddCommGroup M] [Module LL M]
namespace GlobalTheory.NL.CmpCris
theorem _root_.solution {ι : Type} (ex : ι → ℤ → M) (x : ι) : ex x ∈ latSpan (LL := LL) ex :=
  Submodule.subset_span ⟨1, x, (conv_one _).symm⟩
end GlobalTheory.NL.CmpCris

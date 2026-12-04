-- Prove2me | solution 2 for GlobalTheory.FockIsotypic.fis_fockSubst_of_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:51:46.301429+00:00
-- url     : https://prove2.me/submissions/9112e758-dc89-4bec-913c-09cb16993292

import Mathlib
import Definitions.hex_5d.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FisSelfReNonneg
import Definitions.hex_59.hex_41.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TranslateMemCoefLatFn
import Definitions.hex_d3.hex_1d.Def_ReciprocityTheory_DualLattices_FischerSelfNeZero
import Definitions.hex_47.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FischerInnerFormFockSubstitutionUnitaryInvariant
import Theorems.hex_74.hex_1e.Thm_GlobalTheory_FockIsotypic_rename_fockSubst
import Theorems.hex_a1.hex_a9.Thm_GlobalTheory_FockIsotypic_fockMat_conjTranspose_mul
import Theorems.hex_ff.hex_aa.Thm_ReciprocityTheory_PGsh_fischer_rowSubst
import Theorems.hex_f5.hex_5b.Thm_ReciprocityTheory_PGsh_rowSubst_mul
import Theorems.hex_7d.hex_cf.Thm_ReciprocityTheory_PGsh_rowSubst_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.IndefR.Datum Formalism.IndefR.Links MvPolynomial Matrix
open scoped Classical
open GlobalTheory GlobalTheory.FockIsotypic
variable {D : D7} {m n : ℕ}
namespace GlobalTheory.FockIsotypic
theorem _root_.solution (D : D7) (m n : ℕ) (p : D.what₂.Tau → ℕ) (U : GlobalTheory.ExportSeries.GLR D n)
    (hU : ∀ τ, (U τ).val ∈ Matrix.unitaryGroup (Fin n) ℂ) (P Q : PolF D m n) :
    fis (GlobalTheory.ExportSeries.fockSubst p U P) (GlobalTheory.ExportSeries.fockSubst p U Q) = fis P Q := by
  unfold fis
  rw [rename_fockSubst, rename_fockSubst, ReciprocityTheory.PGsh.fischer_rowSubst, ReciprocityTheory.PGsh.rowSubst_mul,
    fockMat_conjTranspose_mul p U hU, ReciprocityTheory.PGsh.rowSubst_one]
end GlobalTheory.FockIsotypic

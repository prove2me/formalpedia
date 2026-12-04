-- Prove2me | solution 1 for Formalism.L2.Col.Dat.Ok.rowsNonzero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:21:22.990181+00:00
-- url     : https://prove2.me/submissions/3f0e442a-1981-44a2-a8c1-8849f97f238d

import Mathlib
import Definitions.hex_c7.hex_1e.Def_Formalism_LocalToGlobal_Columns_RowFormsRank
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_Columns_RowFormsNZs
import Definitions.hex_00.hex_61.Def_Formalism_LocalToGlobal_Columns_RowFormsNZc
import Definitions.hex_a8.hex_46.Def_Formalism_LocalToGlobal_Columns_RowFormsNZw
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Theorems.hex_3e.hex_78.Thm_Formalism_L2_Col_rowsNonzero_of
import Theorems.hex_87.hex_c3.Thm_Formalism_L2_Col_Sizes_g_gt
import Theorems.hex_18.hex_0e.Thm_Formalism_L2_Col_Fields_AbelianUnramifiedExtensionConditions_f_even


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks}
namespace Formalism.L2.Col
namespace Dat.Ok
theorem _root_.solution {D : Dat} (hD : D.Ok) (sel : HeightOneSpectrum (𝓞 D.X.F) → HeightOneSpectrum (𝓞 D.X.E)) {S : Set ℕ}
    (mu : Tup D.X.F D.X.E D.X.K S) (hξ : XiSign D.Pr sel (mu : Chr D.X.F D.X.E D.X.K))
    (P : LevFam D.X.E D.X.K D.R.r D.Pr.vGs) (hP : ∀ w, (P w).H ≤ HU _ D.R.r) : RowsNonzero D.W D.Ch sel mu P :=
  rowsNonzero_of D.W D.Ch sel mu hD.fields hD.fieldsConditions.f_even hD.primes hD.chars hD.wts hD.e_even hD.sizes.g_gt hξ P hP
end Dat.Ok
end Formalism.L2.Col

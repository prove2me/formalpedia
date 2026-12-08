-- Prove2me | solution 2 for Formalism.L2.Col.mtilde_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T00:16:10.241533+00:00
-- url     : https://prove2.me/submissions/8f31e731-9e44-44a6-9a18-b8c5b4a38a39

import Mathlib
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_0f.hex_89.Def_Formalism_LocalToGlobal_Columns_RowFormsGood
import Theorems.hex_90.hex_75.Thm_Formalism_L2_Col_formGSD_good
import Theorems.hex_75.hex_87.Thm_Formalism_L2_Col_rowVal_dualP
import Theorems.hex_01.hex_ff.Thm_Formalism_L2_Col_rowVal_eqv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (P : LevFam X.E X.K R.r Pr.vGs) : (mtildeGSD W Ch sel mu P).Good 1 :=
  formGSD_good hX _ _ (rowVal_eqv W hX _) (rowVal_dualP W hX _)
end Formalism.L2.Col

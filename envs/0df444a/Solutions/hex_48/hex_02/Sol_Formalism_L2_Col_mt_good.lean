-- Prove2me | solution 1 for Formalism.L2.Col.mt_good
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:30:57.481523+00:00
-- url     : https://prove2.me/submissions/7600ba65-bab2-4b77-af41-ca3a16f41b25

import Mathlib
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_0f.hex_89.Def_Formalism_LocalToGlobal_Columns_RowFormsGood
import Theorems.hex_90.hex_75.Thm_Formalism_L2_Col_formGSD_good
import Theorems.hex_cf.hex_7a.Thm_Formalism_L2_Col_mtVal_dualP
import Theorems.hex_54.hex_24.Thm_Formalism_L2_Col_mtVal_eqv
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
theorem solution (hX : X.Ok) (P : LevFam X.E X.K R.r Pr.vGs) (j : ℕ) : (mtGSD W Ch sel mu P j).Good 1 := by
  exact formGSD_good hX _ _ (mtVal_eqv W hX j _) (mtVal_dualP W hX j _)

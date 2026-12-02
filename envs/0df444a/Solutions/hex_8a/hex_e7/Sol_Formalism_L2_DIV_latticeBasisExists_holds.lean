-- Prove2me | solution 1 for Formalism.L2.DIV.latticeBasisExists_holds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T10:30:36.131215+00:00
-- url     : https://prove2.me/submissions/4d1c4e45-24d9-4459-b04f-d74d51976903

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_4b.hex_36.Def_Lemmata_GeneralBFactSecondBisAlt_Imports
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Theorems.hex_71.hex_8f.Thm_GlobalTheory_LatBasisAt_basisAtEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.L2.Col
variable {K : Type} [Field K] [NumberField K]
theorem solution : BasisAtEx := by
  first
  | exact GlobalTheory.LatBasisAt.basisAtEx
  | (intros; exact GlobalTheory.LatBasisAt.basisAtEx)
  | (apply GlobalTheory.LatBasisAt.basisAtEx <;> first | assumption | infer_instance)

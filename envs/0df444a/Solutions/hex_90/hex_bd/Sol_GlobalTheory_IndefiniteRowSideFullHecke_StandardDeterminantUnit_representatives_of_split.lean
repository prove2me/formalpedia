-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.StandardDeterminantUnit.representatives_of_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:28:31.637715+00:00
-- url     : https://prove2.me/submissions/e4630ba4-a16f-4860-955f-9b37869c5e34

import Mathlib
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_d6.hex_73.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StandardDeterminantUnit
import Theorems.hex_c4.hex_f3.Thm_GlobalTheory_IndefiniteRowSideFullHecke_StandardDeterminantUnit_splitNonConj_vT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.StandardDeterminantUnit
open Formalism.L2.Col
namespace GlobalTheory.IndefiniteRowSideFullHecke.StandardDeterminantUnit
theorem _root_.solution (h : RepresentativesSplit) : Representatives :=
  fun X _ _ hPr u n SG d => h X.E n _ SG (splitNonConj_vT hPr u) d
end GlobalTheory.IndefiniteRowSideFullHecke.StandardDeterminantUnit

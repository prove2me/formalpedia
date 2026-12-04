-- Prove2me | solution 1 for Formalism.L2.AtG.EntryG.sumDeg_of_eJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:17:06.120721+00:00
-- url     : https://prove2.me/submissions/160b81be-ab79-4ce3-9635-08abf713b005

import Definitions.hex_1f.hex_55.Def_Formalism_LocalToGlobal_Divisibility_NumbersLink
import Definitions.hex_87.hex_36.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementKer
import Definitions.hex_50.hex_50.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_ColumnBoundOfPaths
import Definitions.hex_ee.hex_d8.Def_Formalism_LocalToGlobal_ExponentGrids_IntegerShiftClosedExponent
import Definitions.hex_aa.hex_4e.Def_Formalism_LocalToGlobal_ExponentGrids_EntryG
import Theorems.hex_5d.hex_0e.Thm_Formalism_L2_DIV_NumDatum_sum_lifts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.AtG Formalism.L2.AtG.EntryG
open Formalism.L2.Col (Fields Sp HomE homAt divLat IsSdLat)
open Formalism.L2.Ker (Amb DVar)
open Formalism.L2.AlgTh (KerStd SplitS JetAtSplit IsQInt GAt)
open Formalism.DivisionValues (vw PlOver)
open Formalism.L2.Indef (DefBase DefSide DefCols)
open Formalism.L2.DIV (PathData EmbAt IsExpansion ColsInt RowsInt LastInt UnitsInt StabDvd)
open Formalism.AtG (PerBd colRhs)
open Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Indef
variable {X : Fields} {Pr : Primes X} {Rk : Ranks} {W : Wts X Pr.Word Rk} {Ch : Chars X Pr Rk.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {Sg : Set ℕ}
namespace Formalism.L2.AtG.EntryG
theorem _root_.solution (N : Formalism.L2.DIV.NumDatum) (Dx : ℕ → ℕ) {J : Type} [Fintype J] (eJ : J ≃ Fin N.R.m) :
    ∑ j, ((Dx ((eJ j).1 + 1) : ℕ) : ℝ) = ∑ l ∈ N.lifts, (Dx l : ℝ) :=
  Formalism.L2.DIV.NumDatum.sum_lifts N (fun l => (Dx l : ℝ)) eJ
end Formalism.L2.AtG.EntryG

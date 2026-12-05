-- Prove2me | solution 1 for GlobalTheory.T.relIndex_twoBlockParahoric_conj_torusDiagElement
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:17:52.645782+00:00
-- url     : https://prove2.me/submissions/0b345e11-1011-4b64-9fb9-cb5d7621a07a

import Mathlib
import Definitions.hex_35.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexTwoBlockParahoricConjTorusDiagElement
import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_c9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexTwoBlockParahoricConjTorusDiagElementStatement
import Theorems.hex_d8.hex_55.Thm_GlobalTheory_ParIdx_relIndex_parahoric_conj_mtor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound
set_option maxHeartbeats 1000000
theorem solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ϖ : kˣ),
    valuation k (ϖ : k) = uniformizer k →
    ∀ (A D : Type) [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] (e : D → ℤ),
    (((parahoric k A D).map (MulAut.conj (mtor (A := A) ϖ e)).toMonoidHom).relIndex (parahoric k A D) : ℝ) =
      (resCard k : ℝ) ^ ((Fintype.card A : ℤ) * sumAbs e) *
        (((KO k D).map (MulAut.conj (torusElt k D ϖ e)).toMonoidHom).relIndex (KO k D) : ℝ) := by
  first | exact @GlobalTheory.ParIdx.relIndex_parahoric_conj_mtor | exact GlobalTheory.ParIdx.relIndex_parahoric_conj_mtor | (intros; apply GlobalTheory.ParIdx.relIndex_parahoric_conj_mtor <;> assumption)

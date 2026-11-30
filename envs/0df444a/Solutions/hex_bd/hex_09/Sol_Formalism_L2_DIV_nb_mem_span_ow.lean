-- Prove2me | solution 1 for Formalism.L2.DIV.nb_mem_span_ow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:40:31.501805+00:00
-- url     : https://prove2.me/submissions/c84ea0a5-b262-4acc-8dd2-728abb74e5cc

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_21.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanLocalIff
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Theorems.hex_49.hex_dc.Thm_GlobalTheory_LocalSpanCriterion_span_local_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix Pointwise
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K : Type} [Field K] [NumberField K]
local notation "Ow" => Formalism.L2.Col.Ow
namespace Formalism.L2.DIV
theorem _root_.solution {V : Type} [AddCommGroup V] [Module (𝓞 K) V] (w : HeightOneSpectrum (𝓞 K)) [Module (Ow w) V]
    [IsScalarTower (𝓞 K) (Ow w) V] (T : Set V) (x : V) :
    x ∈ Submodule.span (Ow w) T ↔ x ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (Submodule.span (𝓞 K) T) := by
  first | exact GlobalTheory.LocalSpanCriterion.span_local_iff .. | (apply GlobalTheory.LocalSpanCriterion.span_local_iff <;> assumption) | (intros; apply GlobalTheory.LocalSpanCriterion.span_local_iff <;> assumption) | (apply @GlobalTheory.LocalSpanCriterion.span_local_iff <;> assumption) | (intros; apply @GlobalTheory.LocalSpanCriterion.span_local_iff <;> assumption) | (apply @GlobalTheory.LocalSpanCriterion.span_local_iff <;> first | assumption | infer_instance) | exact @GlobalTheory.LocalSpanCriterion.span_local_iff K ‹_› ‹_› V ‹_› ‹_› w ‹_› ‹_› T x | exact @GlobalTheory.LocalSpanCriterion.span_local_iff K ‹_› ‹_› V ‹_› ‹_› w ‹_› ‹_› T | exact @GlobalTheory.LocalSpanCriterion.span_local_iff K ‹_› ‹_› V ‹_› ‹_› w ‹_› ‹_› | exact @GlobalTheory.LocalSpanCriterion.span_local_iff K ‹_› ‹_› V ‹_› ‹_› w ‹_› | exact @GlobalTheory.LocalSpanCriterion.span_local_iff K ‹_› ‹_› V ‹_› ‹_› w | exact @GlobalTheory.LocalSpanCriterion.span_local_iff K ‹_› ‹_› V ‹_› ‹_› | exact @GlobalTheory.LocalSpanCriterion.span_local_iff K ‹_› ‹_› V ‹_› | exact @GlobalTheory.LocalSpanCriterion.span_local_iff K ‹_› ‹_› V | exact @GlobalTheory.LocalSpanCriterion.span_local_iff K ‹_› ‹_› | exact @GlobalTheory.LocalSpanCriterion.span_local_iff K ‹_› | exact @GlobalTheory.LocalSpanCriterion.span_local_iff K
end Formalism.L2.DIV

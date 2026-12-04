-- Prove2me | solution 1 for Bridge.TateSpanAlt.exists_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:04:49.624501+00:00
-- url     : https://prove2.me/submissions/61464bd2-a575-43ef-a465-5a7d16329629

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_dc.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfIsIntegral
import Definitions.hex_ee.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvFilD
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_7a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowerSeriesEvaluation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.MemLoc
open scoped Formalism.Per
open Bridge Bridge.TateSpanAlt
namespace Bridge.TateSpanAlt
theorem _root_.solution {L A : Type*} [Field L] [CommRing A] (t : A)
    [hc : IsAdicComplete (Ideal.span {t}) A] (ι : L →+* A) :
    ∃ ev : PowerSeries L →+* A, (∀ c, ev (PowerSeries.C c) = ι c) ∧ ev PowerSeries.X = t := by
  letI : WithIdeal A := ⟨Ideal.span {t}⟩
  letI : UniformSpace L := ⊥
  haveI : DiscreteUniformity L := ⟨rfl⟩
  have hadic : IsAdic (Ideal.span {t}) := rfl
  obtain ⟨h1, h2⟩ := (hadic.isAdicComplete_iff).1 hc
  haveI : IsLinearTopology A A := Ideal.isLinearTopology (Ideal.span {t})
  have hι : Continuous ι := continuous_of_discreteTopology
  have ht : PowerSeries.HasEval t := by
    refine (WithIdeal.isTopologicallyNilpotent_of_mem ?_)
    exact Ideal.mem_span_singleton_self t
  refine ⟨PowerSeries.eval₂Hom hι ht, fun c => ?_, ?_⟩
  · rw [PowerSeries.coe_eval₂Hom]; exact PowerSeries.eval₂_C _ _ _
  · rw [PowerSeries.coe_eval₂Hom]; exact PowerSeries.eval₂_X _ _
end Bridge.TateSpanAlt

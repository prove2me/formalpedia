-- Prove2me | solution 1 for PI.ArtSch.tiltDiv_of_general
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:20:50.668502+00:00
-- url     : https://prove2.me/submissions/654ed0f4-4600-40e6-9886-6e51dd551250

import Mathlib
import Definitions.hex_aa.hex_a1.Def_Formalism_PeriodIntegrals_ArtSch
import Definitions.hex_c3.hex_4b.Def_GroundTheory_PAdicHodge_PerfectoidField
import Definitions.hex_df.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TiltedDivisibility_TiltDivOfGeneral
import Theorems.hex_35.hex_81.Thm_PI_ASDivW_dvd_of_val_le
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace PI.ASDivW
open scoped NNReal
open Ideal
section General
variable {K : Type*} [Field K] {v : Valuation K ℝ≥0} {O : Type*} [CommRing O] [Algebra O K]
  {p : ℕ} [Fact p.Prime] [Fact (¬ IsUnit (p : O))] [IsAdicComplete (span {(p : O)}) O]
variable (hv : v.Integers O)
include hv
end General
end PI.ASDivW
namespace PI.ArtSch
private theorem complete_of_eq {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] (S : Subring K)
    (hS : S = GroundTheory.PAdicHodge.normInteger K) (a : S) (ha : ‖(a : K)‖ < 1) : IsAdicComplete (Ideal.span {a}) S := by
  subst hS
  exact GroundTheory.PAdicHodge.isAdicComplete_span_singleton ha
private theorem norm_eq_val (l : ℕ) [Fact l.Prime] (x : PadicComplex l) : ‖x‖ = (((PadicComplex.valued l).v x : NNReal) : ℝ) := by
  rw [PadicComplex.norm_eq_norm, Valuation.norm_def, PadicComplex.RankOne.hom_eq_embedding, Valuation.embedding_restrict]
private theorem complete_OC (l : ℕ) [Fact l.Prime] : IsAdicComplete (Ideal.span {((l : ℕ) : OC l)}) (OC l) := by
  refine complete_of_eq (PadicComplexInt l).toSubring ?_ ((l : ℕ) : OC l) ?_
  · ext x
    rw [GroundTheory.PAdicHodge.mem_normInteger]
    change (PadicComplex.valued l).v x ≤ 1 ↔ _
    rw [norm_eq_val, ← NNReal.coe_le_coe, NNReal.coe_one]
  · change ‖((l : ℕ) : PadicComplex l)‖ < 1
    have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
    rw [norm_eq_val, PadicComplex.valuation_p]
    push_cast
    rwa [div_lt_one (by linarith)]
end PI.ArtSch
end

set_option autoImplicit false
open PI PI.ArtSch
namespace PI.ArtSch
theorem _root_.solution : TiltDiv := by
  intro l _ x y h
  haveI := complete_OC l
  exact PI.ASDivW.dvd_of_val_le (PadicComplexInt.integers l) x y h
end PI.ArtSch

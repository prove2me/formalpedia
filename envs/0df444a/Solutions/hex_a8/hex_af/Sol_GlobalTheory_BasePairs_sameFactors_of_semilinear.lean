-- Prove2me | solution 1 for GlobalTheory.BasePairs.sameFactors_of_semilinear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:01:20.685804+00:00
-- url     : https://prove2.me/submissions/00bb86fd-7d3c-4f97-86a0-93b791f97559

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_0d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleOfSurjective
import Definitions.hex_88.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionSameSSOfLattices
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleStd
import Definitions.hex_29.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSeriesOfExact
import Definitions.hex_82.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiGammaLatticeFamiliesShiftInclusion
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_71.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivOfSemilinear
import Theorems.hex_60.hex_15.Thm_GlobalTheory_BasePairs_nonempty_equiv_of_semilinear
import Theorems.hex_b2.hex_17.Thm_GlobalTheory_BasePairs_exists_factor_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open scoped LaurentSeries PowerSeries Pointwise
open GlobalTheory GlobalTheory.BasePairs
variable {R R' : Type} [Ring R] [Ring R'] (σ : R →+* R') [RingHomSurjective σ]
variable {M N X Y : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup X] [Module R' X] [AddCommGroup Y] [Module R' Y]
namespace GlobalTheory.BasePairs
theorem _root_.solution (f : M →ₛₗ[σ] X) (hf : Function.Bijective f) (g : N →ₛₗ[σ] Y)
    (hg : Function.Bijective g) (h : SameFactors R M N) : SameFactors R' X Y := by
  obtain ⟨s, t, h1, h2, h3, h4, e, he⟩ := h
  refine ⟨mapSeries σ f hf s, mapSeries σ g hg t, ?_, ?_, ?_, ?_, e, fun i => ?_⟩
  · change Submodule.orderIsoMapComapOfBijective f hf s.head = ⊥
    rw [h1, map_bot]
  · change Submodule.orderIsoMapComapOfBijective f hf s.last = ⊤
    rw [h2, map_top]
  · change Submodule.orderIsoMapComapOfBijective g hg t.head = ⊥
    rw [h3, map_bot]
  · change Submodule.orderIsoMapComapOfBijective g hg t.last = ⊤
    rw [h4, map_top]
  · obtain ⟨u⟩ := he i
    obtain ⟨a, ha⟩ := exists_factor_map σ f hf (s (Fin.castSucc (n := s.length) i)) (s (Fin.succ (n := s.length) i))
    obtain ⟨b, hb⟩ := exists_factor_map σ g hg (t (e i).castSucc) (t (e i).succ)
    exact nonempty_equiv_of_semilinear σ a ha b hb u
end GlobalTheory.BasePairs

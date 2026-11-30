-- Prove2me | solution 1 for GlobalTheory.BasePairs.exists_factor_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:49:10.332106+00:00
-- url     : https://prove2.me/submissions/d269776f-47dc-469c-8132-0b0abdc8eb22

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
theorem _root_.solution (f : M →ₛₗ[σ] X) (hf : Function.Bijective f) (p q : Submodule R M) :
    ∃ u : (↥q ⧸ p.comap q.subtype) →ₛₗ[σ] (↥(q.map f) ⧸ (p.map f).comap (q.map f).subtype),
      Function.Bijective u := by
  let r : ↥q →ₛₗ[σ] ↥(q.map f) := (f.domRestrict q).codRestrict _ fun x => ⟨x, x.2, rfl⟩
  refine ⟨Submodule.mapQ _ _ r fun x hx => ⟨x, hx, rfl⟩, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y, hy, hxy⟩ := (Submodule.Quotient.mk_eq_zero _).1 (show Submodule.Quotient.mk (r x) = 0 from hx)
    rw [Submodule.Quotient.mk_eq_zero]
    have : y = x := hf.1 hxy
    change (x : M) ∈ p
    exact this ▸ hy
  · intro y
    obtain ⟨⟨_, x, hx, rfl⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨Submodule.Quotient.mk ⟨x, hx⟩, rfl⟩
end GlobalTheory.BasePairs

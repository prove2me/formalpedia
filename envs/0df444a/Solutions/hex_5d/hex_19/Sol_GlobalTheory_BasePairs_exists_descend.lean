-- Prove2me | solution 1 for GlobalTheory.BasePairs.exists_descend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:26:25.89674+00:00
-- url     : https://prove2.me/submissions/e9df9823-4d41-461a-9904-9a143af4de66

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
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ff.hex_79.Thm_GlobalTheory_AdmLoc_SameSS_symm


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
variable {O k G : Type} [CommRing O] [Field k] [Algebra O k] [Group G]
variable {M N X Y : Type} [AddCommGroup M] [Module O M] [AddCommGroup N] [Module O N]
  [AddCommGroup X] [Module k X] [Module O X] [IsScalarTower O k X]
  [AddCommGroup Y] [Module k Y] [Module O Y] [IsScalarTower O k Y]
namespace GlobalTheory.BasePairs
theorem _root_.solution {lam : O} (hs : Function.Surjective (algebraMap O k)) (h0 : algebraMap O k lam = 0)
    (q : M →ₗ[O] X) (hq : Function.Surjective q) (hk : KerIs lam q) (f : M →ₗ[O] Y) :
    ∃ a : X →ₗ[k] Y, ∀ x, a (q x) = f x := by
  have hle : LinearMap.ker q ≤ LinearMap.ker f := fun x hx => by
    obtain ⟨y, rfl⟩ := (hk x).1 hx
    rw [LinearMap.mem_ker, map_smul, ← algebraMap_smul k, h0, zero_smul]
  let a : X →ₗ[O] Y := (Submodule.liftQ _ f hle).comp (q.quotKerEquivOfSurjective hq).symm.toLinearMap
  refine ⟨a.extendScalarsOfSurjective hs, fun x => ?_⟩
  change Submodule.liftQ _ f hle ((q.quotKerEquivOfSurjective hq).symm (q x)) = _
  have : (q.quotKerEquivOfSurjective hq).symm (q x) = Submodule.Quotient.mk x := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  rw [this]; rfl
end GlobalTheory.BasePairs

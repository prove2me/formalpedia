-- Prove2me | solution 1 for GlobalTheory.BasePairs.sameSS_twist_residue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:11:29.445615+00:00
-- url     : https://prove2.me/submissions/0b7e4286-bd32-4e19-abb6-482062f14e0a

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
import Theorems.hex_a8.hex_af.Thm_GlobalTheory_BasePairs_sameFactors_of_semilinear
import Theorems.hex_98.hex_e3.Thm_GlobalTheory_BasePairs_twHom_surjective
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
theorem _root_.solution (hs : Function.Surjective (algebraMap O k)) (θ : G →* Oˣ)
    {π : Representation O G M} {π' : Representation O G N} {α : Representation k G X} {α' : Representation k G Y}
    (e : M ≃ₗ[O] X) (he : ∀ g x, e (twistRep π θ g x) = α g (e x))
    (e' : N ≃ₗ[O] Y) (he' : ∀ g x, e' (twistRep π' θ g x) = α' g (e' x)) (h : SameSS π π') : SameSS α α' := by
  have : RingHomSurjective (twHom k θ : MonoidAlgebra O G →+* MonoidAlgebra k G) := ⟨twHom_surjective hs θ⟩
  refine sameFactors_of_semilinear _ (twSemi θ π α e.toLinearMap he) ?_ (twSemi θ π' α' e'.toLinearMap he') ?_ h
  · exact α.asModuleEquiv.symm.bijective.comp (e.bijective.comp π.asModuleEquiv.bijective)
  · exact α'.asModuleEquiv.symm.bijective.comp (e'.bijective.comp π'.asModuleEquiv.bijective)
end GlobalTheory.BasePairs

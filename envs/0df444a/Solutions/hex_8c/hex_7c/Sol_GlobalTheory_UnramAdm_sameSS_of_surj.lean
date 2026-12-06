-- Prove2me | solution 1 for GlobalTheory.UnramAdm.sameSS_of_surj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:33:06.128305+00:00
-- url     : https://prove2.me/submissions/5a8a8297-2b17-4464-98f3-fd40ef44b88a

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_88.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionSameSSOfLattices
import Definitions.hex_03.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusGenDegreeHomToZl
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleClassesPropsOfFlatCoefficient
import Definitions.hex_8c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleQuotientOfFullRepresentation
import Theorems.hex_e5.hex_74.Thm_GlobalTheory_TopSteps_reduction_sameSS_of_lattices
import Theorems.hex_60.hex_1d.Thm_GlobalTheory_UnramAdm_asModule_equiv
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.AdmLoc
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions TensorProduct
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open ReciprocityTheory.Def (Z1 B1 H1 d0 d1 C1)
open scoped Pointwise
section Ss
variable {R : Type} [Ring R]
variable {M N P : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
end Ss
end GlobalTheory.AdmLoc
end
end
section
noncomputable section
namespace GlobalTheory.AdmLoc
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions TensorProduct
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open ReciprocityTheory.Def (Z1 B1 H1 d0 d1 C1)
open scoped Pointwise
section Ss
variable {R : Type} [Ring R]
variable {M N P : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
end Ss
end GlobalTheory.AdmLoc
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct Pointwise
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open ReciprocityTheory.Def (Z1 H1 H2)
noncomputable section
open GlobalTheory GlobalTheory.UnramAdm
variable {G : Type} [Group G] {LL O : Type} [Field LL] [CommRing O] [Algebra O LL]
  {V : Type} [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V] {ρ : Representation LL G V}
theorem solution [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O LL] {lam : O}
    (hl : Irreducible lam) (L L' : Lattice (O := O) ρ) {M : Type} [AddCommGroup M] [Module O M]
    (π : Representation O G M) (q : ↥L.T →ₗ[O] M) (hs : Function.Surjective q)
    (hk : LinearMap.ker q = lam • (⊤ : Submodule O ↥L.T)) (hq : ∀ g x, q (latRep L g x) = π g (q x)) :
    SameSS (modRep (latRep L') lam) π := by
  refine SameFactors.trans (reduction_sameSS_of_lattices ρ L' L lam hl) ?_
  obtain ⟨s, -, h1, h2, -⟩ := reduction_sameSS_of_lattices ρ L L lam hl
  let e : QuotSMulTop lam ↥L.T ≃ₗ[O] M := (Submodule.quotEquivOfEq _ _ hk.symm).trans (q.quotKerEquivOfSurjective hs)
  obtain ⟨f⟩ := asModule_equiv (modRep (latRep L) lam) π e (fun g x => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact hq g x)
  exact SameFactors.of_equiv (isFiniteLength_iff_exists_compositionSeries.mpr ⟨s, h1, h2⟩) f

-- Prove2me | solution 1 for GlobalTheory.BasePairs.nonempty_equiv_of_semilinear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:49:25.409128+00:00
-- url     : https://prove2.me/submissions/3e4e3e57-6451-473f-8867-a3b7a826faea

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
import Theorems.hex_ff.hex_79.Thm_GlobalTheory_AdmLoc_SameSS_symm
import Theorems.hex_88.hex_4b.Thm_GlobalTheory_AdmLoc_SameSS_trans
import Theorems.hex_10.hex_13.Thm_GlobalTheory_PhiGam_Close_key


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
    (hg : Function.Bijective g) (u : M ≃ₗ[R] N) : Nonempty (X ≃ₗ[R'] Y) := by
  let f' : M ≃+ X := AddEquiv.ofBijective f.toAddMonoidHom hf
  let g' : N ≃+ Y := AddEquiv.ofBijective g.toAddMonoidHom hg
  have key : ∀ x, (f'.symm.trans (u.toAddEquiv.trans g')) (f x) = g (u x) := fun x => by
    change g' (u (f'.symm (f' x))) = _
    rw [AddEquiv.symm_apply_apply]; rfl
  refine ⟨{ f'.symm.trans (u.toAddEquiv.trans g') with map_smul' := fun c x => ?_ }⟩
  obtain ⟨c, rfl⟩ := RingHomSurjective.is_surjective (σ := σ) c
  obtain ⟨x, rfl⟩ := hf.2 x
  change (f'.symm.trans (u.toAddEquiv.trans g')) (σ c • f x) = σ c • (f'.symm.trans (u.toAddEquiv.trans g')) (f x)
  rw [← map_smulₛₗ, key, key, map_smul, map_smulₛₗ]
end GlobalTheory.BasePairs

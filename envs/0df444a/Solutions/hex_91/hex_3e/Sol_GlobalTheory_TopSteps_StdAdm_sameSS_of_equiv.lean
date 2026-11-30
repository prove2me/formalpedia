-- Prove2me | solution 1 for GlobalTheory.TopSteps.StdAdm.sameSS_of_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:50:56.159243+00:00
-- url     : https://prove2.me/submissions/a3ee651d-95e5-4c7c-a9ac-39b2c274c91a

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_88.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionSameSSOfLattices
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodCoefficientRingPadicIntegersFinExt
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleStd
import Theorems.hex_13.hex_03.Thm_GlobalTheory_AdmLoc_Admissible_of_equiv
import Theorems.hex_e5.hex_86.Thm_GlobalTheory_AdmLoc_SameSS_of_equiv
import Theorems.hex_88.hex_4b.Thm_GlobalTheory_AdmLoc_SameSS_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open TensorProduct
open scoped LaurentSeries PowerSeries Pointwise
open GlobalTheory GlobalTheory.TopSteps GlobalTheory.TopSteps.StdAdm
variable {O G : Type} [CommRing O] [Group G]
variable {M N P : Type} [AddCommGroup M] [Module O M] [AddCommGroup N] [Module O N] [AddCommGroup P] [Module O P]
namespace GlobalTheory.TopSteps.StdAdm
theorem _root_.solution {π₀ : Representation O G P} {π : Representation O G M} {π' : Representation O G N}
    (h : SameSS π₀ π) (e : M ≃ₗ[O] N) (he : ∀ g x, e (π g x) = π' g (e x)) : SameSS π₀ π' := by
  have hf : IsFiniteLength (MonoidAlgebra O G) π.asModule := by
    obtain ⟨_, t, _, _, h3, h4, _⟩ := h
    exact isFiniteLength_iff_exists_compositionSeries.mpr ⟨t, h3, h4⟩
  exact SameFactors.trans h (SameFactors.of_equiv hf (asModuleIso π π' e he))
end GlobalTheory.TopSteps.StdAdm

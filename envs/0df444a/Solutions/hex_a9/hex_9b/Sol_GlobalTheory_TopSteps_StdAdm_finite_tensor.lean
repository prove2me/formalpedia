-- Prove2me | solution 1 for GlobalTheory.TopSteps.StdAdm.finite_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:31:36.848129+00:00
-- url     : https://prove2.me/submissions/d3a85bc8-4da8-4191-a3c2-fb2eca138e58

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_88.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionSameSSOfLattices
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodCoefficientRingPadicIntegersFinExt
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleStd
import Theorems.hex_13.hex_03.Thm_GlobalTheory_AdmLoc_Admissible_of_equiv
import Theorems.hex_e5.hex_86.Thm_GlobalTheory_AdmLoc_SameSS_of_equiv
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
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open TensorProduct
open scoped LaurentSeries PowerSeries Pointwise
open GlobalTheory GlobalTheory.TopSteps GlobalTheory.TopSteps.StdAdm
variable {O G : Type} [CommRing O] [Group G]
variable {M N P : Type} [AddCommGroup M] [Module O M] [AddCommGroup N] [Module O N] [AddCommGroup P] [Module O P]
namespace GlobalTheory.TopSteps.StdAdm
theorem _root_.solution [Module.Finite O M] [Finite N] : Finite (M ⊗[O] N) := by
  classical
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' O M
  have h1 : Finite (N ⊗[O] (Fin n → O)) :=
    Finite.of_equiv _ (TensorProduct.piScalarRight O O N (Fin n)).symm.toEquiv
  have h2 : Finite (N ⊗[O] M) := Finite.of_surjective _ (LinearMap.lTensor_surjective N hf)
  exact Finite.of_equiv _ (TensorProduct.comm O N M).toEquiv
end GlobalTheory.TopSteps.StdAdm

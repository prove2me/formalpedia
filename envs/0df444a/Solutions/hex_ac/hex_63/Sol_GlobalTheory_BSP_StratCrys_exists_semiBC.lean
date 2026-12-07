-- Prove2me | solution 1 for GlobalTheory.BSP.StratCrys.exists_semiBC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:20:00.692846+00:00
-- url     : https://prove2.me/submissions/d838b623-8066-4cec-a3f8-f80998a7aeb4

import Mathlib
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_0b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSemilinearBaseChangeIffIsBaseChangeStatement
import Definitions.hex_e2.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrismCoverReceivingBreuilKisinStatement
import Definitions.hex_bb.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjectiveAndRangeOfPrismCoverStatement
import Definitions.hex_4c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsStratifiedPhiModuleValueStatement
import Definitions.hex_b0.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsStratifiedValueTransitionBaseChangeStatement
import Definitions.hex_cf.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalizedFractionSemilinearTransitionStatement
import Definitions.hex_ef.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSemilinearBaseChangeLocalizedOfTorsionBoundedStatement
import Definitions.hex_44.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinHomEisensteinSpanAndNonZeroDivisorStatement
import Definitions.hex_ae.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusOnStratifiedValueStatement
import Definitions.hex_51.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StratifiedValueFrobeniusCommTransitionStatement
import Definitions.hex_3c.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearizedFrobeniusInvertibleUpToPowStatement
import Definitions.hex_a9.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFramedFCrystalOfStratifiedPhiModule
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f3.hex_c7.Thm_GlobalTheory_CocycleDescent_isBaseChange
import Theorems.hex_07.hex_4c.Thm_GlobalTheory_T_isSemilinearBaseChange_iff_isBaseChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.StratCrys
namespace GlobalTheory.BSP.StratCrys
theorem _root_.solution {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (M : Type) [AddCommGroup M]
    [Module A M] : ∃ (P : Type) (_ : AddCommGroup P) (_ : Module B P) (u : M →ₛₗ[f] P), SemiBC u := by
  letI := f.toAlgebra
  let u : M →ₛₗ[algebraMap A B] (B ⊗[A] M) :=
    { toFun := fun x => 1 ⊗ₜ x
      map_add' := fun x y => TensorProduct.tmul_add _ _ _
      map_smul' := fun a x => by rw [algebraMap_smul, TensorProduct.tmul_smul] }
  exact ⟨B ⊗[A] M, inferInstance, inferInstance, u,
    (GlobalTheory.T.isSemilinearBaseChange_iff_isBaseChange A B M (B ⊗[A] M) u (TensorProduct.mk A B M 1) fun _ => rfl).2
      (TensorProduct.isBaseChange A M B)⟩
end GlobalTheory.BSP.StratCrys

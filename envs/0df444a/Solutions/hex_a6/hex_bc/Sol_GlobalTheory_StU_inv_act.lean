-- Prove2me | solution 1 for GlobalTheory.StU.inv_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:56:32.588487+00:00
-- url     : https://prove2.me/submissions/20d196ea-388f-4156-8588-fdd3974fbb6d

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_b0.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSemistablePeriodMatrixOfIsSemistable
import Definitions.hex_0b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusMatrixCrystallineModuleOverWitt
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowMulUnramifiedEqWittBcris
import Definitions.hex_38.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodRingCoreCrystallineDeRhamInvariants
import Definitions.hex_b1.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KummerNotCoboundary
import Definitions.hex_4a.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsKurOfActStFixed
import Definitions.hex_b5.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistablePeriodMatrixAtLogZero
import Theorems.hex_04.hex_eb.Thm_GlobalTheory_StU_inv_eq_of
import Theorems.hex_4c.hex_e5.Thm_GlobalTheory_StU_mmap_mul
import Theorems.hex_05.hex_55.Thm_GlobalTheory_StU_mmap_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.StU
open Polynomial
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) {d : ℕ}
variable {K : FinExt l} (R : ↥(GK K) → Matrix (Fin d) (Fin d) ℚ_[l]) (Qm Qi : Matrix (Fin d) (Fin d) (Bst P))
namespace GlobalTheory.StU
theorem _root_.solution (hQQ : Qm * Qi = 1)
    (hQ : ∀ g : ↥(GK K), (R g).map (algebraMap ℚ_[l] (Bst P)) * Qm.map (actSt P (g : GQ l)) = Qm) (g : ↥(GK K)) :
    Qi.map (actSt P (g : GQ l)) = Qi * (R g).map (algebraMap ℚ_[l] (Bst P)) :=
  inv_eq_of Qm Qi _ _ _ (mul_eq_one_comm.1 hQQ) (hQ g) (by rw [← mmap_mul, hQQ, mmap_one])
end GlobalTheory.StU

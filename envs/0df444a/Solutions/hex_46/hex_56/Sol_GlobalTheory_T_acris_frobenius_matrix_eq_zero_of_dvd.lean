-- Prove2me | solution 1 for GlobalTheory.T.acris_frobenius_matrix_eq_zero_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:35:30.043363+00:00
-- url     : https://prove2.me/submissions/7de6ea2b-0eca-434a-ae56-943ed2323f17

import Mathlib
import Definitions.hex_87.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisFrobeniusMatrixEqZeroOfDvd
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_fe.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisFrobeniusMatrixEqZeroOfDvdStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_02.hex_79.Thm_GlobalTheory_BKLim_acris_frob_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (d c : ℕ) (D₀ F F' : Matrix (Fin d) (Fin d) (Per.Acris l)), (∀ i j, ((algebraMap (Ainf l) (Per.Acris l)).comp bk.ev) X ∣ D₀ i j) → (l : Per.Acris l) ^ c • D₀ = F * D₀.map (phiA l) * F' → D₀ = 0 := by
  first | exact @GlobalTheory.BKLim.acris_frob_eq_zero | exact GlobalTheory.BKLim.acris_frob_eq_zero | (intros; apply GlobalTheory.BKLim.acris_frob_eq_zero <;> assumption)
end _root_.GlobalTheory.T

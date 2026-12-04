-- Prove2me | solution 1 for GlobalTheory.CoverTrace.norm_zC_le_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:16:49.258315+00:00
-- url     : https://prove2.me/submissions/99d84e3b-f0cd-4445-bc8f-1a41ececbc49

import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_f1.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TracePowEqAlongLatticeTowerCover
import Theorems.hex_29.hex_08.Thm_GlobalTheory_CoverTrace_norm_zC
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_2a.Thm_GlobalTheory_UnramValue_norm_le_one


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
noncomputable section
open GlobalTheory GlobalTheory.CoverTrace
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CoverTrace
theorem _root_.solution {x : ℤ_[l]} {m : ℕ} (h : (l : ℤ_[l]) ^ m ∣ x) :
    ‖((algebraMap (Om l) ℂ_[l]).comp (zOm l)) x‖ ≤ ((l : ℝ) ^ m)⁻¹ := by
  obtain ⟨y, rfl⟩ := h
  rw [norm_zC, norm_mul, norm_pow, PadicInt.norm_p, inv_pow]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one y)
end GlobalTheory.CoverTrace

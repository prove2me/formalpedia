-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DualSm.conj_invA_mem_Sm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:46:02.311097+00:00
-- url     : https://prove2.me/submissions/9d0a6122-8d3b-4092-9eed-8a2ab8ffbe05

import Mathlib
import Definitions.hex_b9.hex_1b.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_GelfandKazhdanDuality_IsCuspFormDualMap
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_3a.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothConjugateInverseMem
import Theorems.hex_91.hex_81.Thm_GlobalTheory_CompanionTheory_DualSm_chart_dual
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair GlobalTheory.DiscSpec PositivityTheory.PRW.GKD GlobalTheory.ThetaPull GlobalTheory.SmGL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DualSm
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CompanionTheory.DualSm
theorem _root_.solution {φ : GA E a → ℂ} (hφ : φ ∈ Sm E a) :
    (fun g => star (φ (invA E a g))) ∈ Sm E a := fun g =>
  (Complex.conjCLE.contDiff.comp_contDiffOn ((hφ (invA E a g)).comp
    (fun x hx => (trL.contDiff.contDiffAt.comp x (invL_smooth.1 x hx)).contDiffWithinAt)
    fun _ hx => (chart_dual φ g hx).2)).congr fun _ hx => (chart_dual φ g hx).1
end GlobalTheory.CompanionTheory.DualSm

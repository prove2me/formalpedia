-- Prove2me | solution 1 for CompanionTheory.ThKR.continuous_Bm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:34:17.173518+00:00
-- url     : https://prove2.me/submissions/d8f23606-a5f1-4e48-8740-daea428a90f5

import Definitions.hex_47.hex_8e.Def_CompanionTheory_ThickeningEstimates_LieGroupReduction_SiegelCore
import Definitions.hex_e8.hex_d7.Def_CompanionTheory_ThickeningEstimates_SiegelDomainEstimates_LeHeightOfIsTorusElt
import Definitions.hex_aa.hex_bc.Def_CompanionTheory_ThickeningEstimates_LieGroupReduction_SiegelAbs
import Theorems.hex_f0.hex_28.Thm_CompanionTheory_ThKR_continuous_matHom_val
import Theorems.hex_a0.hex_aa.Thm_CompanionTheory_ThKEst_Sieg_rId_add
import Theorems.hex_51.hex_de.Thm_CompanionTheory_ThKEst_Sieg_rId_inf
import Theorems.hex_79.hex_de.Thm_CompanionTheory_ThKEst_Sieg_rId_snd
import Theorems.hex_33.hex_4e.Thm_GlobalTheory_Doubling_isTopologicalRing_tens
import Theorems.hex_4e.hex_56.Thm_P2M_CompanionTheory_ThKEst_Sieg_rId_zero__95fadfe44b40


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.AdelicU GlobalTheory.SiegelSet
open Formalism.UG (cT)
open CompanionTheory.ThKEst (rId)
open CompanionTheory.ThKEst.Sieg (rId_add rId_zero' rId_snd rId_inf)
open CompanionTheory CompanionTheory.ThKR
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n r : ℕ} {J : Matrix (Fin n) (Fin n) E} {X Y : Matrix (Fin n) (Fin r) E}
namespace CompanionTheory.ThKR
theorem _root_.solution : Continuous (Bm σ J X Y) := by
  have := GlobalTheory.Doubling.isTopologicalRing_tens (F := F) (E := E) (R := AF F)
  unfold Bm coefM
  exact continuous_const.matrix_mul ((continuous_matHom_val (σ := σ) (J := J)).matrix_mul continuous_const)
end CompanionTheory.ThKR

-- Prove2me | solution 1 for GlobalTheory.IndTraceZero.not_conj_mem_flagM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:30:07.608519+00:00
-- url     : https://prove2.me/submissions/726a9f5f-bc80-404c-8356-c72b103ff032

import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_19.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PseudocoefficientTraceVanishes
import Theorems.hex_1c.hex_82.Thm_GlobalTheory_IndTraceZero_IsSplit_commute
import Theorems.hex_e2.hex_fa.Thm_GlobalTheory_IndTraceZero_not_isSplit_subset_compact
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_1e.hex_cc.Thm_GlobalTheory_ClassParam_Intw_mul
import Theorems.hex_5b.hex_f1.Thm_GlobalTheory_ClassParam_Iso_mul
import Theorems.hex_ab.hex_e9.Thm_GlobalTheory_Orb_IsRegSS_commute
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open GlobalTheory.HCChar GlobalTheory.Orb GlobalTheory.FlagLeviGroup
open GlobalTheory GlobalTheory.IndTraceZero
variable {n a : ℕ} {ε : Fin n → Bool} {j : Fin a → ℕ} {W : GlobalTheory.RealInd.Flag n a}
namespace GlobalTheory.IndTraceZero
theorem _root_.solution (hW : IsIsoFlag ε j W) (hj : ∀ i, 1 ≤ j i) (ha : a ≠ 0) {s : UJ ε}
    (hK : IsCompact (cent s : Set (UJ ε))) (x : UJ ε) : x * s * x⁻¹ ∉ flagM ε W := by
  intro hx
  refine not_isSplit_subset_compact hW hj ha (hK.image (f := fun g => x * g * x⁻¹)
    ((continuous_const.mul continuous_id).mul continuous_const)) fun r => ?_
  obtain ⟨t, ht, -⟩ := exists_isSplit hW (fun _ => r)
  have hc := IsSplit.commute hW ht hx
  refine ⟨t, ⟨x⁻¹ * t * x, mem_cent.2 ?_, by group⟩, ht⟩
  calc x⁻¹ * t * x * s = x⁻¹ * (t * (x * s * x⁻¹)) * x := by group
    _ = x⁻¹ * ((x * s * x⁻¹) * t) * x := by rw [hc]
    _ = s * (x⁻¹ * t * x) := by group
end GlobalTheory.IndTraceZero

-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SobComplete.Dw_sub_of_sm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T21:26:04.995651+00:00
-- url     : https://prove2.me/submissions/e6c624e3-f89f-4170-b54d-cd15d22808a2

import Mathlib
import Definitions.hex_00.hex_64.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CasselmanWallachAdm
import Definitions.hex_87.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchurLemmaEquivariantPairBoundedFunctionsStatement
import Definitions.hex_cc.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CasselmanWallachOfHyp
import Definitions.hex_01.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CuspFormMapValuesCompactSobolevBound
import Definitions.hex_9e.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothVecCompleteOfUnitary
import Theorems.hex_89.hex_d1.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Dw_add
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_5a.hex_92.Thm_GlobalTheory_SmoothForms_SecondKind_sm_iff
import Theorems.hex_b3.hex_c0.Thm_GlobalTheory_TypeSum_Dw_add
import Theorems.hex_6e.hex_ff.Thm_GlobalTheory_TypeSum_sm_iff
import Theorems.hex_d6.hex_91.Thm_PI_UnitaryGroupMassFormula_UsCost_sm_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta Matrix MeasureTheory GlobalTheory.SmoothGlob Filter
open GlobalTheory.TypeSum GlobalTheory.LowTypeDetermined
open scoped Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SobComplete
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace GlobalTheory.CompanionTheory.SobComplete
theorem _root_.solution {σ : Mx n → (H →L[ℂ] H)} (hσ : IsURepOn (UJset ε) σ) {l : List (Mx n)}
    (hl : ∀ X ∈ l, X ∈ lieSet ε) {x y : H} (hx : Sm ε σ x) (hy : Sm ε σ y) :
    Dw σ l (x - y) = Dw σ l x - Dw σ l y := by
  have hxy : Sm ε σ (x - y) := sm_iff.2 (Submodule.sub_mem _ (sm_iff.1 hx) (sm_iff.1 hy))
  have h := Dw_add hσ hl hxy hy
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]
end GlobalTheory.CompanionTheory.SobComplete

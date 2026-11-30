-- Prove2me | solution 1 for PI.AmpRootHaarW.perp_esI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:15:57.149585+00:00
-- url     : https://prove2.me/submissions/2bc45525-53d0-4af7-99b6-69523c8e7512

import Definitions.hex_a4.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_NegOnePowMulSelf
import Definitions.hex_f2.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupJacobian_ContinuousRootCoords
import Definitions.hex_78.hex_a5.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_ReverseCauchySchwarzHolds
import Definitions.hex_b7.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupHaar_MatEqZeroOfSpan
import Theorems.hex_00.hex_94.Thm_PI_AmpRootHaarW_Hpk_mulVec_eI
import Theorems.hex_2a.hex_80.Thm_PI_AmpRootHaarW_gv_inl
import Theorems.hex_0b.hex_1d.Thm_PI_AmpRootHaarW_gv_inr
import Theorems.hex_57.hex_d7.Thm_PI_AmpRootHaarW_uh_ct_H

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.AmpRootHaarW
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon PI.AmpRootJacW
variable {k r : ℕ}
namespace PI.AmpRootHaarW
theorem _root_.solution {z z' : Fin (2 * r + k + 1) → ℂ} {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hg : g ∈ UH (Hpk k r)) {v : Fin (2 * r + k + 1) → ℂ} (hv : (GV k r z z' g)ᴴ *ᵥ (Hpk k r *ᵥ v) = 0) :
    (∀ b : Fin r, v (esI k r b) = 0) ∧ (∀ b : Fin r, (g⁻¹ *ᵥ v) (esI k r b) = 0) := by
  refine ⟨fun b => ?_, fun b => ?_⟩
  · have := congrFun hv (Sum.inl (Fin.castSucc b))
    rw [gv_inl, Hpk_mulVec_eI] at this
    exact this
  · have := congrFun hv (Sum.inr (Fin.castSucc b))
    rw [gv_inr, Matrix.mulVec_mulVec, uh_ct_H hg, ← Matrix.mulVec_mulVec, Hpk_mulVec_eI] at this
    exact this
end PI.AmpRootHaarW

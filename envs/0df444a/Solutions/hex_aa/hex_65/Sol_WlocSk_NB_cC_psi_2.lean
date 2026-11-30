-- Prove2me | solution 2 for WlocSk.NB.cC_psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T14:25:33.754675+00:00
-- url     : https://prove2.me/submissions/4b54c9d9-c1d4-4708-841e-00e237a89e8a

import Definitions.hex_f3.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_DDMulApply
import Definitions.hex_3e.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilpotentChartRightInverse
import Theorems.hex_1b.hex_14.Thm_WlocSk_NB_det_of_lowId
import Theorems.hex_82.hex_bf.Thm_WlocSk_NB_cA_psi
import Theorems.hex_9e.hex_a9.Thm_WlocSk_NB_adj_eq
import Theorems.hex_35.hex_28.Thm_WlocSk_NB_cM_psi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants
noncomputable section
open WlocSk WlocSk.NB
variable {k r : ℕ}
namespace WlocSk.NB
theorem _root_.solution {g : Mx k r} (hc : ColB g) (hu : g ∈ UH (Hpk k r)) : cC (psiC g) (psiR g) = bC g := by
  unfold cC
  rw [cA_psi hc, cM_psi hc hu]
  unfold mof
  have hdet : (bA g).det = 1 := det_of_lowId (fun a b hba => hc.aa a b hba)
  rw [← Matrix.mul_assoc, ← adj_eq hc hu, Matrix.mul_adjugate, hdet, one_smul, Matrix.one_mul]
end WlocSk.NB

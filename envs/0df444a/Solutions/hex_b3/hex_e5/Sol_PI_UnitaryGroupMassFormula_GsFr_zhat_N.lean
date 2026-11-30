-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.zhat_N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:52:19.393672+00:00
-- url     : https://prove2.me/submissions/f36f71aa-82f4-4c9b-8e83-256a6fd0d913

import Definitions.hex_e0.hex_9f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_MemXspIff
import Definitions.hex_a0.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_HermBvecEI
import Theorems.hex_7e.hex_93.Thm_Formalism_FourierDecayAlt_P_C2x7_one_mem_UW
import Theorems.hex_df.hex_dc.Thm_Formalism_FourierDecayAlt_P_unipotent_radical_closed
import Theorems.hex_ad.hex_11.Thm_Formalism_FourierDecayAlt_P_zhat_equivalence
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_57.hex_79.Thm_PI_PolynomialProperness_one_mem_UW
import Theorems.hex_1c.hex_5d.Thm_PI_QuotSetU_UnitaryGroupMassFormula_SW_one_mem_UW
import Theorems.hex_0c.hex_61.Thm_PI_UnitaryGroupMassFormula_DLm_Gram_one_mem_UW


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ}
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution {z z' : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) (hz' : C2.StdZ k r z') {n n' : B.Mat k r}
    (hn : n ∈ Nset k r) (hn' : n' ∈ Nset k r) (y : B.Mat k r) :
    Zhat k r z z' (n * y * n') = (C2.uMap k r z n⁻¹)ᴴ * Zhat k r z z' y * C2.uMap k r z' n' := by
  have Nc := Formalism.FourierDecayAlt.P.unipotent_radical_closed k r
  have hni := Nc.inv_mem n hn
  have h := Formalism.FourierDecayAlt.P.zhat_equivalence k r z z' hz hz' n⁻¹ ⟨1, one_mem_UW z, n⁻¹, hni, (one_mul _).symm⟩
    n' ⟨1, one_mem_UW z', n', hn', (one_mul _).symm⟩ y
  rwa [Matrix.nonsing_inv_nonsing_inv n (Nc.unit n hn)] at h
end PI.UnitaryGroupMassFormula.GsFr

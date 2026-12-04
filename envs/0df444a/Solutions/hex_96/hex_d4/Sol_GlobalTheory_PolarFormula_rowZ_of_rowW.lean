-- Prove2me | solution 1 for GlobalTheory.PolarFormula.rowZ_of_rowW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:50:28.130729+00:00
-- url     : https://prove2.me/submissions/0b8f0579-9874-4af3-bbb4-c524754e5f23

import Mathlib
import Definitions.hex_6b.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalPol
import Definitions.hex_5c.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowDivRowWeight
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_46.hex_19.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RealLocalDeltaNabla
import Definitions.hex_1e.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationOperatorFormulaGroupAndProjectors
import Theorems.hex_92.hex_1b.Thm_GlobalTheory_LvT_KerLat_weight_rowZ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.GradedWeylDivisibility
open GlobalTheory GlobalTheory.PolarFormula
namespace GlobalTheory.PolarFormula
theorem _root_.solution {O : Type} [CommRing O] {N : ℕ} (w : Fin N → ℕ) (h : MvPolynomial (Fin N × Fin N) O)
    (hh : IsWeightedHomogeneous (rowW N N) h w) :
    IsWeightedHomogeneous (GlobalTheory.LvT.KerLat.rowZ N N) h (fun c => (w c : ℤ)) := by
  intro d hd
  funext c
  rw [GlobalTheory.LvT.KerLat.weight_rowZ, hh hd]
end GlobalTheory.PolarFormula

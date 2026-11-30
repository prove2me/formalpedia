-- Prove2me | solution 1 for P2M_GlobalTheory_DecGapBound_Phi_one__523992d8c204
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:43:07.588004+00:00
-- url     : https://prove2.me/submissions/7cd9e9d6-8365-4030-8276-54f99d3d54bf

import Mathlib
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_e2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdLeadMinorDecay
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Definitions.hex_51.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemUJsetOfKset
import Definitions.hex_b9.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DecGapOfFormula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder
open GlobalTheory GlobalTheory.DecGapBound
namespace GlobalTheory.DecGapBound
theorem _root_.solution {n : ℕ} (lam : Fin n → ℝ) : Phi lam (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  unfold GlobalTheory.Dec.Phi
  refine Finset.prod_eq_one fun i _ => ?_
  have e : leadMinor (1 : Matrix (Fin n) (Fin n) ℂ) (i.val + 1) i.isLt = 1 := by
    unfold leadMinor
    rw [Matrix.submatrix_one _ (Fin.castLE_injective _), Matrix.det_one]
  rw [e, _root_.one_zpow]
end GlobalTheory.DecGapBound

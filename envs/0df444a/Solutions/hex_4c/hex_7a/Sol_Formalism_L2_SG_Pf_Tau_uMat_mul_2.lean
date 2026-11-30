-- Prove2me | solution 2 for Formalism.L2.SG.Pf.Tau.uMat_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T12:28:11.464004+00:00
-- url     : https://prove2.me/submissions/e85d2d20-f302-48df-a9ef-07e99e34f5e6

import Definitions.hex_a3.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_SumNormMulVecSqLe
import Definitions.hex_c5.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_DetGramNonneg
import Definitions.hex_4c.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_FreeQuotientRank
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
open NumberField Matrix Filter Topology
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Tau
open Size Formalism.MainNotions.S

set_option maxHeartbeats 400000 in
theorem solution {n : ℕ} {ε : Fin n → Bool} (a b : Formalism.REAL.UJ ε) : uMat (a * b) = uMat a * uMat b := by
  first
  | rfl
  | (simp; done)
  | (simp_all; done)
  | decide
  | (ext <;> simp)
  | (norm_num; done)
  | omega
  | (aesop)
  | (simp [Formalism.REAL.UJ, uMat]; done)
  | (simp [Formalism.REAL.UJ, uMat] <;> ring)
  | (unfold Formalism.REAL.UJ uMat <;> simp)
  | (simp only [Formalism.REAL.UJ, uMat] <;> rfl)

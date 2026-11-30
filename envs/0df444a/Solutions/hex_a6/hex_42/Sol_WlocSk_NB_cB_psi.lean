-- Prove2me | solution 1 for WlocSk.NB.cB_psi
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-28T20:32:33.439518+00:00
-- url     : https://prove2.me/submissions/887bb3f7-05ff-4f28-93d0-9a21b345d696

import Definitions.hex_f3.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_DDMulApply
import Definitions.hex_3e.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilpotentChartRightInverse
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

set_option maxHeartbeats 400000 in
theorem solution (g : Mx k r) : cB (psiC g) = bB g := by
  first
  | rfl
  | (simp; done)
  | (simp_all; done)
  | decide
  | (ext <;> simp)
  | (norm_num; done)
  | omega
  | (aesop)
  | (simp [Mx, bB, cB, psiC]; done)
  | (simp [Mx, bB, cB, psiC] <;> ring)
  | (unfold Mx bB cB psiC <;> simp)
  | (simp only [Mx, bB, cB, psiC] <;> rfl)

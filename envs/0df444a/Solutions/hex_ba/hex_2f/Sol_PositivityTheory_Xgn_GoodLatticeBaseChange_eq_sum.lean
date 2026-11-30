-- Prove2me | solution 1 for PositivityTheory.Xgn.GoodLatticeBaseChange.eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:47:25.419145+00:00
-- url     : https://prove2.me/submissions/0f4090ad-eaa6-4756-8eba-bf11e257c2db

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_53.hex_67.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XDotdualBc
import Definitions.hex_a4.hex_c3.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSummandBc
import Definitions.hex_38.hex_d8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSummandOfQuot
import Definitions.hex_13.hex_dd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XGraphRestrictBc
import Definitions.hex_b0.hex_4c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_FirstLatticeBaseChange
import Theorems.hex_76.hex_2b.Thm_PositivityTheory_Xgn_GoodLatticeBaseChange_bc_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.GoodLatticeBaseChange
open PositivityTheory.Xgn.A_graph_restrict_bc PositivityTheory.Xgn.A_summand_of_quot
variable {o Ω C : Type} [CommRing o] [Field Ω] [Field C] [Algebra o Ω] [Algebra o C] [Algebra Ω C]
  (R : Subalgebra o Ω) (RC : Subalgebra o C)
namespace PositivityTheory.Xgn.GoodLatticeBaseChange
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] (g : ι → C) (c : Ω) :
    algebraMap Ω C c • g = ∑ x, g x • bcMap Ω C ι (c • Pi.single x 1) := by
  funext y
  simp only [Finset.sum_apply, Pi.smul_apply, bc_apply, smul_eq_mul]
  rw [Finset.sum_eq_single y]
  · simp [mul_comm]
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb.symm]
  · simp
end PositivityTheory.Xgn.GoodLatticeBaseChange

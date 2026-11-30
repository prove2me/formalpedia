-- Prove2me | solution 1 for Formalism.L2.Th1.F2.cm_sign_eq_period_sign
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:45:21.653954+00:00
-- url     : https://prove2.me/submissions/94c32e3a-4a14-4871-8697-835e77a76dbb

import Definitions.hex_9e.hex_1a.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_ThetaTranslationOperatorApply
import Definitions.hex_e6.hex_38.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_Th0TranslateProduct
import Definitions.hex_12.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdChar
import Definitions.hex_25.hex_2a.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_TwoTorsionOffKernelsExists
import Theorems.hex_44.hex_04.Thm_Formalism_L2_Th1_F2_exp_pi_int
import Theorems.hex_2c.hex_18.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SC_semi
import Theorems.hex_90.hex_bf.Thm_Formalism_L2_Th1_F2_koszul_homology_eq
import Theorems.hex_08.hex_f2.Thm_Formalism_L2_Th1_F_Cm2_exp_pi_int
import Theorems.hex_20.hex_d9.Thm_Formalism_L2_Th1_F_PeriodAreaSignLemmas_exp_pi_int
import Theorems.hex_d2.hex_ee.Thm_Formalism_L2_Th1_F_ThetaZeroHermitianLemmas_exp_pi_int
import Theorems.hex_b0.hex_bb.Thm_Formalism_L2_Th1_H_exp_pi_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F2
open Formalism.L2.GlobalTheoryTheory Formalism.MainNotions Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
namespace Formalism.L2.Th1.F2
theorem _root_.solution (d : ℕ) (L : PeriodPair) (hst : HasCM d L.lattice.toAddSubgroup) (x : ℂ) (hx : x ∈ L.lattice) :
    al1 d L.lattice.toAddSubgroup x = SC.aa L d x := by
  obtain ⟨m, hm⟩ := (SC.semi (L := L) (d := d) hst).1 x hx
  unfold al1 SC.aa
  rw [koszul_homology_eq, hm, exp_pi_int]
  have : Real.sqrt d / 2 * (F.herm L x x).re = (m : ℝ) := hm
  rw [this, round_intCast]
end Formalism.L2.Th1.F2

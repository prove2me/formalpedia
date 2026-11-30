-- Prove2me | solution 1 for Formalism.L2.Th1.F2.theta_zero_witness_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:19:40.549527+00:00
-- url     : https://prove2.me/submissions/1ae07f61-3cd4-433e-8cf2-f754b9ef3263

import Definitions.hex_9e.hex_1a.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_ThetaTranslationOperatorApply
import Definitions.hex_e6.hex_38.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_Th0TranslateProduct
import Definitions.hex_12.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdChar
import Definitions.hex_25.hex_2a.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_TwoTorsionOffKernelsExists
import Theorems.hex_92.hex_0a.Thm_Formalism_L2_Th1_F2_cm_sign_eq_period_sign
import Theorems.hex_af.hex_77.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SC_char_eq
import Theorems.hex_73.hex_db.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SC_half_notMem
import Theorems.hex_2c.hex_18.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SC_semi
import Theorems.hex_be.hex_98.Thm_Formalism_L2_Th1_F2_thetaTranslationOperator_apply
import Theorems.hex_5e.hex_d0.Thm_Formalism_L2_Th1_F_th0Basic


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
theorem _root_.solution : ThetaZeroWitness := by
  intro d L ω₀ hd hst h0 hθ hθ'
  have hhalf : ω₀ / 2 ∉ L.lattice := SC.half_notMem (L := L) (d := d) hst h0 hθ hθ'
  obtain ⟨hdiff, hone, -, -, hq⟩ := F.th0Basic L ω₀ h0 hhalf
  refine ⟨hdiff, fun x hx z => ?_, hone⟩
  have hx' : x ∈ L.lattice := hx
  have hchar := SC.char_eq (L := L) (d := d) hst h0 hθ hθ' hd x hx'
  have hpm := (SC.semi (L := L) (d := d) hst).2.1 x hx'
  rw [cm_sign_eq_period_sign d L hst x hx', thetaTranslationOperator_apply]
  unfold F.opU
  rw [hq x hx' z]
  have hc : F.semiChar L x * Complex.exp ((Real.pi : ℂ) * Complex.I * (F.altE L x ω₀ : ℂ)) = SC.aa L d x := hchar.symm
  rw [hc]
  have hsq : SC.aa L d x * SC.aa L d x = 1 := by
    rcases hpm with h | h <;> rw [h] <;> norm_num
  have hexp : Complex.exp ((Real.pi : ℂ) * F.herm L z x + (Real.pi : ℂ) * F.herm L x x / 2)
      * Complex.exp (-(Real.pi : ℂ) * F.herm L z x - (Real.pi : ℂ) * F.herm L x x / 2) = 1 := by
    rw [← Complex.exp_add]
    convert Complex.exp_zero using 2
    ring
  calc _ = (SC.aa L d x * SC.aa L d x) * (Complex.exp ((Real.pi : ℂ) * F.herm L z x + (Real.pi : ℂ) * F.herm L x x / 2)
      * Complex.exp (-(Real.pi : ℂ) * F.herm L z x - (Real.pi : ℂ) * F.herm L x x / 2)) * F.th0 L (ω₀ / 2) z := by ring
    _ = _ := by rw [hsq, hexp]; ring
end Formalism.L2.Th1.F2

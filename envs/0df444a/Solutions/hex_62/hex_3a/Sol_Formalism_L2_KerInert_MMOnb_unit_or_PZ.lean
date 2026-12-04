-- Prove2me | solution 1 for Formalism.L2.KerInert.MMOnb.unit_or_PZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:27:30.81365+00:00
-- url     : https://prove2.me/submissions/5245aadc-b8a3-4d0e-b835-d095e2f5757a

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_4e.hex_d4.Thm_Formalism_L2_Th1_H_IsQuadFn_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.MMOnb
variable {D : D7}
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.FrobeniusOrbits
variable (p : ℕ) [hp : Fact p.Prime]
namespace Formalism.L2.KerInert.MMOnb
theorem _root_.solution {q : ℚ} (hz : Zp p q) : (¬ (p : ℤ) ∣ q.num ∧ ¬ p ∣ q.den) ∨ PZ p q := by
  obtain ⟨a, b, hb, hq⟩ := hz
  have hden : ¬ p ∣ q.den := by
    intro h
    have h1 : ((q.den : ℤ)) ∣ (b : ℤ) := by
      have := Rat.den_dvd a b
      rw [Rat.divInt_eq_div] at this
      rw [hq]
      exact this
    exact hb (Int.natCast_dvd_natCast.1 ((Int.natCast_dvd_natCast.2 h).trans h1))
  by_cases hn : (p : ℤ) ∣ q.num
  · right
    obtain ⟨c, hc⟩ := hn
    refine ⟨c, q.den, hden, ?_⟩
    conv_lhs => rw [← Rat.num_div_den q, hc]
    push_cast
    ring
  · exact Or.inl ⟨hn, hden⟩
end Formalism.L2.KerInert.MMOnb

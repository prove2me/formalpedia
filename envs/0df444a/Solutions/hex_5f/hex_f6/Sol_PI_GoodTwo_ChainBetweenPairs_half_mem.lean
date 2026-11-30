-- Prove2me | solution 1 for PI.GoodTwo.ChainBetweenPairs.half_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:45:31.021193+00:00
-- url     : https://prove2.me/submissions/1c10ee30-b501-46cc-aadb-a0151cbf010f

import Definitions.hex_71.hex_f3.Def_Formalism_PeriodIntegrals_GoodTwo
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_f8.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ChainPA
import Definitions.hex_5c.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ChainPB
import Theorems.hex_df.hex_a4.Thm_PI_GoodTwo_ChainBetweenPairs_int_mul_mem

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
open PI PI.GoodTwo PI.GoodTwo.ChainBetweenPairs
open Formalism.L2.Th1.CM (HasCMBy omegaK)
open Formalism.L2.Th1.F (scalePair MulStable)
namespace PI.GoodTwo.ChainBetweenPairs
theorem _root_.solution (L : PeriodPair) (w : ℂ) (p q : ℤ) (hw : (p : ℂ) * L.ω₁ + q * L.ω₂ = 2 * w)
    (h : (p : ZMod 2) = 0 ∧ (q : ZMod 2) = 0) : w ∈ L.lattice := by
  obtain ⟨hp, hq⟩ := h
  obtain ⟨p', rfl⟩ : (2 : ℤ) ∣ p := (ZMod.intCast_zmod_eq_zero_iff_dvd p 2).mp hp
  obtain ⟨q', rfl⟩ : (2 : ℤ) ∣ q := (ZMod.intCast_zmod_eq_zero_iff_dvd q 2).mp hq
  have hw' : w = (p' : ℂ) * L.ω₁ + q' * L.ω₂ := by
    push_cast at hw
    linear_combination (-1 / 2 : ℂ) * hw
  rw [hw']
  exact add_mem (int_mul_mem L p' L.ω₁_mem_lattice) (int_mul_mem L q' L.ω₂_mem_lattice)
end PI.GoodTwo.ChainBetweenPairs

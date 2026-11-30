-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount.torsionFree_sat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:47:50.23835+00:00
-- url     : https://prove2.me/submissions/65711324-ec1a-4ac5-8a32-d19dd956310c

import Mathlib
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_1b.hex_7f.Def_Formalism_TruncatedSeriesCounting_EtaDeterminantPolynomialIdentities
import Definitions.hex_87.hex_19.Def_Formalism_SharpRestriction_LevelLetterCocycles_LengthNeTopOfSmul
import Theorems.hex_2a.hex_96.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_DCount_dvd_pow_of_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount
open Module PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount
theorem _root_.solution {R : Type} [AddCommGroup R] [Module O R] (l : O)
    (hl : l ∈ IsLocalRing.maximalIdeal O) (R' : Submodule O R) :
    Module.IsTorsionFree O (R ⧸ satL l R') := by
  refine ⟨fun r hr a b hab => ?_⟩
  have hr0 : r ≠ 0 := hr.ne_zero
  obtain ⟨n, s, hs⟩ := dvd_pow_of_ne_zero l hl hr0
  induction a using Submodule.Quotient.induction_on with | H a => ?_
  induction b using Submodule.Quotient.induction_on with | H b => ?_
  simp only [← Submodule.Quotient.mk_smul] at hab
  rw [Submodule.Quotient.eq] at hab ⊢
  obtain ⟨t, ht⟩ := hab
  refine ⟨t + n, ?_⟩
  have : l ^ (t + n) • (a - b) = s • (l ^ t • (r • a - r • b)) := by
    rw [← smul_sub, smul_comm (l ^ t) r, smul_smul s r, mul_comm s r, ← hs, smul_smul,
      ← pow_add, add_comm n t]
  rw [this]
  exact R'.smul_mem s ht
end Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount

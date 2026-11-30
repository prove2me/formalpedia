-- Prove2me | solution 1 for PI.GalTorsConj.W.conj_weierstrassP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T09:42:09.67181+00:00
-- url     : https://prove2.me/submissions/9197644b-9cc3-410e-8cd5-c96e7f2d80a3

import Mathlib
import Definitions.hex_97.hex_a9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaloisTorsionConjugacy_MulDefs
import Definitions.hex_c6.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaloisTorsionConjugacy_AddLaw
import Definitions.hex_1c.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaloisTorsionConjugacy_AddDbl
import Definitions.hex_7f.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaloisTorsionConjugacy_WpOnto
import Definitions.hex_aa.hex_df.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaloisTorsionConjugacy_MulMain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.GalTorsConj PI.GalTorsConj.W
open Formalism.L2.Th1.F
variable {M₁ : IntermediateField ℚ ℂ} {ρ₁ : M₁ →ₐ[ℚ] ℂ}
namespace PI.GalTorsConj.W
theorem _root_.solution {L L' : PeriodPair} {t t' : ℂ} (h : St L L' M₁ ρ₁ t t') (ht : t ∉ L.lattice) :
    Cj1 M₁ ρ₁ (L.weierstrassP t) (L'.weierstrassP t') ∧
      Cj1 M₁ ρ₁ (L.derivWeierstrassP t) (L'.derivWeierstrassP t') := by
  rcases h with ⟨a, -⟩ | ⟨-, -, hx, hy, e1, e2⟩
  · exact absurd a ht
  · exact ⟨⟨hx, e1.symm⟩, ⟨hy, e2.symm⟩⟩
end PI.GalTorsConj.W

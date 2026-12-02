-- Prove2me | solution 1 for UpperTheory.Gal.Mod.spValsub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:38:37.952089+00:00
-- url     : https://prove2.me/submissions/ee4c1f44-a8d4-4e25-bc7f-d2f5abe64677

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_3d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonicPolynomialsHaveRootsIffIntegrallyClosedAlgCStatement
import Definitions.hex_05.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsAlgClosedResidueFieldOfAic
import Definitions.hex_a3.hex_17.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PSpValsub
import Theorems.hex_3f.hex_0a.Thm_GlobalTheory_GenusTwoPureComparison_Cmp_sh_of_aic
import Theorems.hex_02.hex_b8.Thm_GlobalTheory_T_monicPolynomialsHaveRoots_iff_integrallyClosed_algClosed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace UpperTheory.Gal.Mod
theorem _root_.solution :
    ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (V : ValuationSubring Ω), AIC V ∧ SH V := by
  intro Ω _ _ V
  have hclosed : IsAlgClosed (FractionRing V) :=
    IsAlgClosed.of_ringEquiv Ω (FractionRing V)
      (IsLocalization.algEquiv (nonZeroDivisors V) Ω (FractionRing V)).toRingEquiv
  have hA : AIC V := (GlobalTheory.T.monicPolynomialsHaveRoots_iff_integrallyClosed_algClosed V).2 ⟨inferInstance, hclosed⟩
  exact ⟨hA, GlobalTheory.GenusTwoPureComparison.Cmp.sh_of_aic hA⟩
end UpperTheory.Gal.Mod

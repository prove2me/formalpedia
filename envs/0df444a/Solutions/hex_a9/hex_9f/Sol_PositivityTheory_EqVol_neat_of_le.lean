-- Prove2me | solution 1 for PositivityTheory.EqVol.neat_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:38:00.609234+00:00
-- url     : https://prove2.me/submissions/1964d26e-5f16-49d6-b6dc-742aa7b75bfd

import Definitions.hex_42.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowEqOneOfIsIntegralOfMulComplexConjEqOneAlt
import Definitions.hex_63.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RootOfUnityEqOneOfSubOneMemSpan
import Definitions.hex_f2.hex_07.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemIdealSmulTopIffForallDual
import Definitions.hex_87.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IdealInfSmulTopOfProjective
import Definitions.hex_20.hex_d0.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_DiagMulVecTmul
import Definitions.hex_4d.hex_bc.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_InfSpanNeBot
import Definitions.hex_24.hex_fc.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_RmulScalOne
import Theorems.hex_68.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_pow_eq_one_of_isIntegral_of_mul_complexConj_eq_one
import Theorems.hex_f0.hex_7a.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_rootOfUnity_eq_one_of_sub_one_mem_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.EqVol
open Matrix NumberField MeasureTheory GlobalTheory.CompanionTheory.Ar.Cmp ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
  ReciprocityTheory.L2DbarEstimates
namespace PositivityTheory.EqVol
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E] (M : ℕ) (𝔞 : Ideal (𝓞 E)) (hM : 3 ≤ M)
    (h : 𝔞 ≤ Ideal.span {(M : 𝓞 E)}) : Neat (IsCMField.complexConj E) 𝔞 := by
  intro z hz hz1
  obtain ⟨n, hn, e⟩ := pow_eq_one_of_isIntegral_of_mul_complexConj_eq_one E z z.2 hz
  exact rootOfUnity_eq_one_of_sub_one_mem_span E z n M hn hM (by exact_mod_cast e) (h hz1)
end PositivityTheory.EqVol

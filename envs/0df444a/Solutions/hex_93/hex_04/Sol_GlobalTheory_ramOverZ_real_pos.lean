-- Prove2me | solution 1 for GlobalTheory.ramOverZ_real_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:04:22.781525+00:00
-- url     : https://prove2.me/submissions/65b22795-fc7a-4498-bc92-6b2312a18c03

import Mathlib
import Definitions.hex_ee.hex_92.Def_Formalism_LocalToGlobal_ProjectiveLattices_CombAlgOfCombBound
import Definitions.hex_f8.hex_ab.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_SpanResCharNeBot
import Definitions.hex_6d.hex_82.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RamOverZRealPos
import Theorems.hex_ff.hex_81.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_H1algLink_ramOverZ_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {K : Type} [Field K] [NumberField K] (la : HeightOneSpectrum (𝓞 K)) :
    (0 : ℝ) < (ramOverZ la : ℝ) := by
  exact_mod_cast Nat.pos_of_ne_zero (Formalism.MainNotions.ModuliIntegralCharts.H1.H1algLink.ramOverZ_ne_zero la)
end GlobalTheory

-- Prove2me | solution 1 for GlobalTheory.T.height_comparison_local_green
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T18:48:40.24759+00:00
-- url     : https://prove2.me/submissions/92995c90-b226-447b-8114-5a52972b755a

import Mathlib
import Definitions.hex_14.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightComparisonLocalGreen
import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_49.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightComparisonLocalGreenStatement
import Theorems.hex_6c.hex_8c.Thm_GlobalTheory_TrueGeo_Adl_abs_ht_sub_ht_with_lg_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier AlgebraicGeometry CategoryTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] {C : CxSt F} {Y : Var F} (A : Adl C Y)
    (g : ∀ v : HeightOneSpectrum (𝓞 F), Ext v → AlgPt Y → ℝ) (x : Y.X) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (b : HeightOneSpectrum (𝓞 F) → ℝ) (K : ℝ), 0 ≤ K →
    (∀ v ∉ S, ∀ e y, A.lg v e y = g v e y) → (∀ v e y, |A.lg v e y - g v e y| ≤ b v) →
    ∑ v ∈ S, b v ≤ ((A.n : ℕ) : ℝ) * (Module.finrank ℚ F : ℝ) * K →
    |A.ht x - ({ A with lg := g } : Adl C Y).ht x| ≤ K := by
  first | exact @GlobalTheory.TrueGeo.Adl.abs_ht_sub_ht_with_lg_le | exact GlobalTheory.TrueGeo.Adl.abs_ht_sub_ht_with_lg_le | (intros; apply GlobalTheory.TrueGeo.Adl.abs_ht_sub_ht_with_lg_le <;> assumption)
end _root_.GlobalTheory.T

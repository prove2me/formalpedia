-- Prove2me | solution 1 for GlobalTheory.IsomModN.exists_approx_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:55:42.335582+00:00
-- url     : https://prove2.me/submissions/e728b250-6a62-46f8-b19d-c11b77f26346

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_ad.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsIsometryModPrimePow
import Theorems.hex_c1.hex_5e.Thm_GlobalTheory_AdLat_strong_approximation_mod_nat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory
open IsDedekindDomain GlobalTheory.SelfDualGenus
open scoped Matrix nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.IsomModN
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.IsomModN
theorem _root_.solution {K : Type} [Field K] [NumberField K] {n : ℕ} (hn : 0 < n)
    (c : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletionIntegers K) :
    ∃ s : 𝓞 K, ∀ v : HeightOneSpectrum (𝓞 K), ∃ a : v.adicCompletionIntegers K,
      c v = algebraMap (𝓞 K) _ s + n • a := by
  let y : FiniteAdeleRing (𝓞 K) K :=
    ⟨fun v => (c v : v.adicCompletion K), Filter.Eventually.of_forall fun v => (c v).2⟩
  obtain ⟨s, a, ha, h⟩ := (GlobalTheory.AdLat.strong_approximation_mod_nat K n hn).2 y fun v => (c v).2
  refine ⟨s, fun v => ⟨⟨a v, ha v⟩, Subtype.ext ?_⟩⟩
  exact congrArg (fun t : FiniteAdeleRing (𝓞 K) K => t v) h
end GlobalTheory.IsomModN

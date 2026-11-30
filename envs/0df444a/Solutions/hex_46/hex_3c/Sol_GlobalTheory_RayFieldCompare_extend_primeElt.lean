-- Prove2me | solution 1 for GlobalTheory.RayFieldCompare.extend_primeElt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T08:53:41.272913+00:00
-- url     : https://prove2.me/submissions/88af67f0-05d6-4200-b936-c3f890eeb2ec

import Mathlib
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_4f.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_RayPrincipalIdeals
import Definitions.hex_89.hex_db.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ForallHeckeIdealIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RayFieldCompare
open NumberField IsDedekindDomain GlobalTheory.NT GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals
open scoped nonZeroDivisors Pointwise
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.RayFieldCompare
theorem _root_.solution {A : Type*} [CommGroup A] (𝔪 : Ideal (𝓞 K)) (f : HeightOneSpectrum (𝓞 K) → A)
    (𝔭 : HeightOneSpectrum (𝓞 K)) (h : ¬ 𝔭.asIdeal ∣ 𝔪) : extend 𝔪 f (primeElt 𝔪 𝔭 h) = f 𝔭 := by
  change ∏ᶠ 𝔮, f 𝔮 ^ FractionalIdeal.count K 𝔮 (𝔭.asIdeal : FractionalIdeal (𝓞 K)⁰ K) = _
  rw [finprod_eq_single _ 𝔭, FractionalIdeal.count_self, zpow_one]
  intro 𝔮 hq
  rw [FractionalIdeal.count_maximal_coprime K 𝔮 hq.symm, zpow_zero]
end GlobalTheory.RayFieldCompare

-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittakerC.PW.Lam_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:45:27.311884+00:00
-- url     : https://prove2.me/submissions/f58e4fd7-1f80-487b-b6dd-7ef85af0a094

import Mathlib
import Definitions.hex_34.hex_f7.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_InstMeasurableSpaceU2
import Definitions.hex_44.hex_62.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EqZeroOfForallIntegralCoeff
import Definitions.hex_6b.hex_31.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_PeterWeyl
import Theorems.hex_3b.hex_9d.Thm_GroundTheory_Automorphic_ArchWhittakerC_PW_integrable_Lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittakerC
open GroundTheory.Automorphic.ArchWhittakerC.PW
open Matrix MeasureTheory Complex Finset Polynomial
variable (g : U2 → ℂ)
variable {g}
namespace GroundTheory.Automorphic.ArchWhittakerC.PW
theorem _root_.solution (hg : Continuous g) (q : ℤ) {ι : Type*} (s : Finset ι) {f : ι → U2 → ℂ}
    (hf : ∀ i, Continuous (f i)) : abelian₂ g q (fun k => ∑ i ∈ s, f i k) = ∑ i ∈ s, abelian₂ g q (f i) := by
  unfold abelian₂
  rw [← integral_finset_sum s (fun i _ => integrable_Lam hg q (hf i))]
  congr 1; funext k; rw [Finset.sum_mul, Finset.sum_mul]
end GroundTheory.Automorphic.ArchWhittakerC.PW

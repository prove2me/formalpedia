-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreLiftMap_of_isWeightedHomogeneous_c9e03f528589
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:09:49.223201+00:00
-- url     : https://prove2.me/submissions/e20c21f4-4b18-4204-8874-e281baf9c700

import Mathlib
import Definitions.hex_f9.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideLast
import Definitions.hex_e6.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreInclWeightedHomogeneousComponent
import Theorems.hex_d3.hex_86.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreLiftMap_monomial_67647be4d83f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing IsMultiProjPrime)
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} {F : Type} [Field F]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (W : Ideal (MRing ι F)) {f : MRing (segreIdx ι) F}
    {e : Unit ⊕ K → ℕ} (hf : IsWeightedHomogeneous (NumbersDVR.blockWeight (segreIdx ι)) f e) :
    ∃ a, segreLiftMap ι F W f = Polynomial.X ^ e (Sum.inl ()) * Polynomial.C a := by
  classical
  choose a ha using fun s => segreLiftMap_monomial W s (coeff s f)
  refine ⟨∑ s ∈ f.support, a s, ?_⟩
  conv_lhs => rw [f.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [ha s, hf (mem_support_iff.mp hs)]
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization

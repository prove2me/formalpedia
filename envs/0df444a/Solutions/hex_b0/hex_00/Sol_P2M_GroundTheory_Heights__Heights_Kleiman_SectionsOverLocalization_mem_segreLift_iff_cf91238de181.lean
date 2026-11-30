-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_segreLift_iff_cf91238de181
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:21:28.843938+00:00
-- url     : https://prove2.me/submissions/de304486-1be4-435f-8a46-28688905df65

import Mathlib
import Definitions.hex_14.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreLiftVal
import Definitions.hex_98.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsWeightedHomogeneousAevalOfHom
import Theorems.hex_7d.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreLiftMap_of_homog_37f85036bb74
import Theorems.hex_d6.hex_12.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isWeightedHomogeneous_segreTDeg_b73a46ad0957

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
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing blockWeight gradedPiece hilbFn)
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K] (ι : K → Type)
variable (R : Type*) [CommRing R]
variable {ι R}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (W : Ideal (MRing ι R)) {f : MRing (segreIdx ι) R} {M : Unit ⊕ K → ℕ}
    (hf : IsWeightedHomogeneous (blockWeight (segreIdx ι)) f M) :
    f ∈ segreLift ι R W ↔ segreFlat ι R f ∈ W := by
  rw [segreLift, RingHom.mem_ker,
    segreLiftMap_of_homog W (isWeightedHomogeneous_segreTDeg hf), Polynomial.X_pow_mul,
    Polynomial.C_mul_X_pow_eq_monomial, Polynomial.monomial_eq_zero_iff,
    Ideal.Quotient.eq_zero_iff_mem]
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization

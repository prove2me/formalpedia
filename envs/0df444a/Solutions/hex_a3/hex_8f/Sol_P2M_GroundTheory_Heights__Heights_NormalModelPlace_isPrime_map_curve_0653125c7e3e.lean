-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NormalModelPlace_isPrime_map_curve_0653125c7e3e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:07:49.524009+00:00
-- url     : https://prove2.me/submissions/9dafc467-6abb-4212-84e1-3ade22bd466c

import Mathlib
import Definitions.hex_b6.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StNormalModelPlace
import Definitions.hex_b2.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PNormalModelPlace
import Theorems.hex_51.hex_be.Thm_P2M_GroundTheory_Heights__Heights_NormalModelPlace_le_ker_firstCoords_d5df89b39617

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.NormalModelPlace
variable {n : ℕ} {J : Ideal (MvPolynomial (Fin n) ℂ)} (M : IndefiniteRowSideFullHecke.ComplexSets.NormalModel J) (w : Fin n ⊕ Fin M.m → ℂ)
namespace GroundTheory.Heights₂.Heights.NormalModelPlace
theorem _root_.solution (hJ : J.IsPrime) (hw : w ∈ IndefiniteRowSideFullHecke.ComplexSets.zeroSetIn M.ideal) :
    (J.map (algebraMap (MvPolynomial (Fin n) ℂ)
      (Localization.AtPrime (RingHom.ker (eval (IndefiniteRowSideFullHecke.ComplexSets.firstCoords w) :
        MvPolynomial (Fin n) ℂ →+* ℂ))))).IsPrime :=
  IsLocalization.isPrime_of_isPrime_disjoint
    (RingHom.ker (eval (IndefiniteRowSideFullHecke.ComplexSets.firstCoords w) : MvPolynomial (Fin n) ℂ →+* ℂ)).primeCompl _ _ hJ
    (Set.disjoint_left.2 fun _ ha hJ => (Ideal.mem_primeCompl_iff.1 ha) (le_ker_firstCoords M w hw hJ))
end GroundTheory.Heights₂.Heights.NormalModelPlace

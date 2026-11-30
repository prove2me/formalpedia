-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isWeightedHomogeneous_aeval_of_hom_e21b3a360e5c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:40:11.484125+00:00
-- url     : https://prove2.me/submissions/02031346-d2a5-40dd-8fbb-830b74c1eee3

import Mathlib
import Definitions.hex_14.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreLiftVal
import Definitions.hex_98.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsWeightedHomogeneousAevalOfHom
import Theorems.hex_7a.hex_30.Thm_GroundTheory_Arith_Toric_LowerBound_pow
import Theorems.hex_cb.hex_66.Thm_GroundTheory_Arith_Toric_LowerBound_sum
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing blockWeight gradedPiece hilbFn)
noncomputable section
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution {σ τ M M' R : Type*} [CommSemiring R]
    [AddCommMonoid M] [AddCommMonoid M'] {w : σ → M} {w' : τ → M'} (L : M →+ M')
    (g : σ → MvPolynomial τ R) (hg : ∀ v, IsWeightedHomogeneous w' (g v) (L (w v)))
    {p : MvPolynomial σ R} {m : M} (hp : IsWeightedHomogeneous w p m) :
    IsWeightedHomogeneous w' (aeval g p) (L m) := by
  rw [p.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  have hdm : Finsupp.weight w d = m := hp (mem_support_iff.mp hd)
  rw [aeval_monomial, algebraMap_eq]
  refine IsWeightedHomogeneous.C_mul ?_ _
  have : L m = ∑ v ∈ d.support, d v • L (w v) := by
    rw [← hdm, Finsupp.weight_apply, Finsupp.sum, map_sum]
    simp only [map_nsmul]
  rw [this]
  exact IsWeightedHomogeneous.prod _ _ _ fun v _ => (hg v).pow _
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization

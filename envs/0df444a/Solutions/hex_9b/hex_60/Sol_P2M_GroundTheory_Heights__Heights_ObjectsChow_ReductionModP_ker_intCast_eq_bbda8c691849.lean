-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ObjectsChow_ReductionModP_ker_intCast_eq_bbda8c691849
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:00:38.392141+00:00
-- url     : https://prove2.me/submissions/cc56ef55-5b7e-4833-8871-04c8f695806e

import Mathlib
import Definitions.hex_18.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsReductionModP
import Definitions.hex_93.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PGenericFibreIdeal
import Definitions.hex_40.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PReductionModP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open GroundTheory.Heights₂.Heights.ObjectsChow
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsMultiProjPrime)
open GroundTheory.Heights₂.Heights.ObjectsChow.ReductionModP
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GroundTheory.Heights₂.Heights.ObjectsChow.ReductionModP
theorem _root_.solution {F : Type} [Field F] {p : ℕ} (hp : p.Prime) (hpF : ((p : ℤ) : F) = 0) :
    RingHom.ker (Int.castRingHom F) = Ideal.span {(p : ℤ)} := by
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  refine (hmax.eq_of_le (RingHom.ker_ne_top _) ?_).symm
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact hpF
end GroundTheory.Heights₂.Heights.ObjectsChow.ReductionModP

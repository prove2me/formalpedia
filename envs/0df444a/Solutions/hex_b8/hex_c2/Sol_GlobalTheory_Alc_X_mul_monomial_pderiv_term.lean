-- Prove2me | solution 1 for GlobalTheory.Alc.X_mul_monomial_pderiv_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:54:31.722056+00:00
-- url     : https://prove2.me/submissions/c9c9e13d-ccc0-4178-8905-da0c622a3d8e

import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodTopBot
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_64.hex_78.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RowPolarizationOperatorsActionOnRowWeight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions GlobalTheory.Alc
open GlobalTheory GlobalTheory.Alc
namespace GlobalTheory.Alc
theorem _root_.solution {R : Type} [CommRing R] {r n : ℕ} (a b : Fin r) (s : Fin n)
    (d : Fin r × Fin n →₀ ℕ) (c : R) :
    X (a, s) * pderiv (b, s) (monomial d c) =
      monomial (Finsupp.single (a, s) 1 + (d - Finsupp.single (b, s) 1)) (c * (d (b, s) : R)) := by
  rw [pderiv_monomial, X, monomial_mul, one_mul]
end GlobalTheory.Alc

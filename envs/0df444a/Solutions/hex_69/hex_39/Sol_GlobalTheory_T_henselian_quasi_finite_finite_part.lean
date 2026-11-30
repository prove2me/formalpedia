-- Prove2me | solution 1 for GlobalTheory.T.henselian_quasi_finite_finite_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:27:25.825983+00:00
-- url     : https://prove2.me/submissions/5fee1a13-1649-4255-9624-651b1eb8d34f

import Mathlib
import Definitions.hex_78.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HenselianQuasiFiniteFinitePart
import Mathlib
import Definitions.hex_73.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HenselianQuasiFiniteFinitePartStatement
import Theorems.hex_c4.hex_63.Thm_GlobalTheory_CompanionTheory_Ar_BT_exists_isFinite_open_of_henselian
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [HenselianLocalRing R] (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of R)) [LocallyQuasiFinite f] [LocallyOfFiniteType f] [IsSeparated f] [QuasiCompact f], ∃ U : X.Opens, IsFinite (U.ι ≫ f) ∧ ∀ x : X, f x = IsLocalRing.closedPoint R → x ∈ U := by
  first | exact @GlobalTheory.CompanionTheory.Ar.BT.exists_isFinite_open_of_henselian | exact GlobalTheory.CompanionTheory.Ar.BT.exists_isFinite_open_of_henselian | (intros; apply GlobalTheory.CompanionTheory.Ar.BT.exists_isFinite_open_of_henselian <;> assumption)
end _root_.GlobalTheory.T

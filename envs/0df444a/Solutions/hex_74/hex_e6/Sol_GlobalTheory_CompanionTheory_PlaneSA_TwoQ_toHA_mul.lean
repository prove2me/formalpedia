-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.TwoQ.toHA_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:49:03.093804+00:00
-- url     : https://prove2.me/submissions/c3bf55be-8485-4b9b-a3e0-ed124270b13a

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_4c.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnisotropicQuaternionNormOneCompactStatement
import Definitions.hex_ee.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitePlaceNormOneCompactSupportStatement
import Definitions.hex_df.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneApproxOfQuaternionApprox
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.TwoQ
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {d β : F}
namespace GlobalTheory.CompanionTheory.PlaneSA.TwoQ
theorem _root_.solution {R : Type} [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) {ξ : E} (hξ : ξ ^ 2 = algebraMap F E d)
    (hσ : σ ξ = -ξ) {x y z : Q d β R} (hx : qn x = 1) (hy : qn y = 1) (hz : qn z = 1) (e : z = x * y) :
    toHA σ hξ hσ z hz = toHA σ hξ hσ x hx * toHA σ hξ hσ y hy := by
  subst e
  apply Subtype.ext
  apply Units.ext
  exact th_mul (xh_sq hξ) x y
end GlobalTheory.CompanionTheory.PlaneSA.TwoQ

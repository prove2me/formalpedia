-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.TwoQ.cont_th
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:48:46.074362+00:00
-- url     : https://prove2.me/submissions/753bc193-2e81-45bb-b1e2-a456e7434cf9

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_4c.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnisotropicQuaternionNormOneCompactStatement
import Definitions.hex_ee.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitePlaceNormOneCompactSupportStatement
import Definitions.hex_df.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneApproxOfQuaternionApprox
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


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
theorem _root_.solution (ξ : E) : Continuous fun x : Q d β (AF F) => thR (AF F) E ξ x := by
  haveI : IsModuleTopology (AF F) (AF F ⊗[F] E) := ⟨rfl⟩
  haveI : IsTopologicalRing (AF F ⊗[F] E) := IsModuleTopology.isTopologicalRing (AF F) _
  have hι : Continuous (algebraMap (AF F) (AF F ⊗[F] E)) :=
    IsModuleTopology.continuous_of_linearMap (Algebra.linearMap (AF F) (AF F ⊗[F] E))
  have a0 : Continuous fun x : Q d β (AF F) => algebraMap (AF F) (AF F ⊗[F] E) x.re := hι.comp continuous_re
  have a1 : Continuous fun x : Q d β (AF F) => algebraMap (AF F) (AF F ⊗[F] E) x.imI := hι.comp continuous_imI
  have a2 : Continuous fun x : Q d β (AF F) => algebraMap (AF F) (AF F ⊗[F] E) x.imJ := hι.comp continuous_imJ
  have a3 : Continuous fun x : Q d β (AF F) => algebraMap (AF F) (AF F ⊗[F] E) x.imK := hι.comp continuous_imK
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact a0.add (a1.mul continuous_const)
  · exact continuous_const.mul (a2.add (a3.mul continuous_const))
  · exact a2.sub (a3.mul continuous_const)
  · exact a0.sub (a1.mul continuous_const)
end GlobalTheory.CompanionTheory.PlaneSA.TwoQ

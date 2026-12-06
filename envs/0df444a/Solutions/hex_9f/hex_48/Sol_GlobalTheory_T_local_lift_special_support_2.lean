-- Prove2me | solution 2 for GlobalTheory.T.local_lift_special_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T23:25:09.33742+00:00
-- url     : https://prove2.me/submissions/9a3d022f-0942-4324-9b2e-888a3f66770b

import Mathlib
import Definitions.hex_2e.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLiftSpecialSupport
import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_8e.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLiftSpecialSupportStatement
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_f4.hex_ad.Thm_GlobalTheory_CompanionTheory_SaGen_LiftSupp_lift_det_one_mem_supp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ {M : ℕ} (J : Matrix (Fin M) (Fin M) E), ∀ {K : Type} [NontriviallyNormedField K] [Algebra F K] (P : PlaceMap F K) (L : HA K σ J →* HA (AF F) σ J), IsLift P σ J L → ∀ x : HA K σ J, ((HA.mat K σ J x).1 : Matrix (Fin M) (Fin M) (K ⊗[F] E)).det = 1 → L x ∈ SUSupp σ J (P.inj 1) := by
  first | exact @GlobalTheory.CompanionTheory.SaGen.LiftSupp.lift_det_one_mem_supp | exact GlobalTheory.CompanionTheory.SaGen.LiftSupp.lift_det_one_mem_supp | (intros; apply GlobalTheory.CompanionTheory.SaGen.LiftSupp.lift_det_one_mem_supp <;> assumption)
end _root_.GlobalTheory.T

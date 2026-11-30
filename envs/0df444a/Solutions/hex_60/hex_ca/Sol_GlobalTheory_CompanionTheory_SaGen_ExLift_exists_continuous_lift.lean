-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.ExLift.exists_continuous_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:28:37.000534+00:00
-- url     : https://prove2.me/submissions/414010d8-47a6-4bbe-af22-3538ac2c6765

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_7c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsContinuousLocalLift
import Theorems.hex_00.hex_3b.Thm_GlobalTheory_CompanionTheory_SaGen_ExLift_liftHA_isLift
import Theorems.hex_eb.hex_63.Thm_GlobalTheory_CompanionTheory_SaGen_ExLift_continuous_liftHA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.ExLift
namespace GlobalTheory.CompanionTheory.SaGen.ExLift
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ {M : ℕ} (J : Matrix (Fin M) (Fin M) E), IsHermND σ J →
    ∀ {K : Type} [NontriviallyNormedField K] [Algebra F K] (P : PlaceMap F K),
      ∃ L : HA K σ J →* HA (AF F) σ J, Continuous L ∧ IsLift P σ J L := by
  intro F E _ _ _ _ _ σ _ M J _ K _ _ P
  haveI : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
  exact ⟨liftHA P σ J, continuous_liftHA P σ J, liftHA_isLift P σ J⟩
end GlobalTheory.CompanionTheory.SaGen.ExLift

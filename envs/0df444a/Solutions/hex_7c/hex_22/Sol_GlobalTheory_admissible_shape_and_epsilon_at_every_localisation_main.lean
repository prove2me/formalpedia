-- Prove2me | solution 1 for GlobalTheory.admissible_shape_and_epsilon_at_every_localisation.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:08:23.213326+00:00
-- url     : https://prove2.me/submissions/afe49161-7ca5-4c1d-8c14-16b046d6060e

import Mathlib
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_2c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameFixedLift
import Definitions.hex_ec.hex_f4.Def_Development_AutomorphicArithmetic_CyclotomicBounds_FiniteDimensionalRoots
import Definitions.hex_7d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleShapeAndEpsilonAtEveryLocalisation
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_CycInertial_main
import Theorems.hex_e5.hex_81.Thm_GlobalTheory_InertiaLift_main
import Theorems.hex_99.hex_c6.Thm_GlobalTheory_TameFixedLift_main
import Theorems.hex_cb.hex_4b.Thm_UpperTheory_KStar_Cyc_kw_le_roots


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open GlobalTheory GlobalTheory.admissible_shape_and_epsilon_at_every_localisation
namespace GlobalTheory.admissible_shape_and_epsilon_at_every_localisation
theorem _root_.solution : ∀ (D : D7) (i : D.nd.Loc), TruncatedSeriesCountingIdentities.CyclotomicCompletionAdmissible (D := D) i ∧ TruncatedSeriesCountingIdentities.CyclotomicInertiaImage (D := D) i := by
  intro D i
  refine ⟨fun w hw => ?_, GlobalTheory.TameFixedLift.main D.nd i⟩
  exact UpperTheory.KStar.Cyc.kw_le_roots D.host.toHostRaw (D.nbr i w hw)
end GlobalTheory.admissible_shape_and_epsilon_at_every_localisation

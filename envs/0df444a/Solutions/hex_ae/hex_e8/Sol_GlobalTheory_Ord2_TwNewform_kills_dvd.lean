-- Prove2me | solution 1 for GlobalTheory.Ord2.TwNewform.kills_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T17:07:18.941269+00:00
-- url     : https://prove2.me/submissions/969bd1c6-0961-4d37-9ed5-2a3821ec2ff9

import Mathlib
import Definitions.hex_c8.hex_a6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_Imports
import Definitions.hex_53.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_GalUnitary
import Definitions.hex_be.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_RepNewform
import Definitions.hex_91.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_RankTwoAutomorphyDescendsFromAbelianCMToRat
import Definitions.hex_24.hex_fd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_DenseRangeUnitsR
import Definitions.hex_b2.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_AutBridge
import Definitions.hex_84.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_AlgOfCyc
import Definitions.hex_f3.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_NewformAut
import Definitions.hex_c8.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_NewformTwistNorms_AutomorphicNewformOfHyp
import Definitions.hex_ba.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_NewformTwistNorms_NewformOfAdmissibleTwist
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.TwNewform
namespace GlobalTheory.Ord2.TwNewform
theorem _root_.solution {Ω : Type} [Field Ω] [Algebra ℚ Ω] {C : Type} [Monoid C] {M N : ℕ} {χ : G ℚ Ω →* C}
    (h : KillsMu M χ) (hMN : M ∣ N) : KillsMu N χ := fun s hs => h s fun ζ hζ => hs ζ (by
  obtain ⟨c, rfl⟩ := hMN
  rw [pow_mul, hζ, one_pow])
end GlobalTheory.Ord2.TwNewform

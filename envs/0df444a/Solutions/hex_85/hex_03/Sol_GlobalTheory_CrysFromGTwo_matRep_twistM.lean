-- Prove2me | solution 1 for GlobalTheory.CrysFromGTwo.matRep_twistM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T03:09:09.296964+00:00
-- url     : https://prove2.me/submissions/4af36619-f033-4899-8d2f-94f178d1cd79

import Mathlib
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_58.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsConstituentOfIsBlockSum
import Definitions.hex_9e.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysInclusion
import Definitions.hex_0e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineTwistCrystallineCharacterJumpsShift
import Definitions.hex_ed.hex_0e.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LiftingConditionOfWindows
import Definitions.hex_27.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoefficientExtensionDecomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.CrysFromGTwo
namespace GlobalTheory.CrysFromGTwo
theorem _root_.solution {K Γ : Type} [Field K] [Group Γ] {k : ℕ} (M : Γ →* Matrix (Fin k) (Fin k) K)
    (χ : Γ →* Kˣ) (g : Γ) (v : Fin k → K) :
    matRep (twistM M χ) g v = ((χ g : Kˣ) : K) • matRep M g v := by
  change (((χ g : Kˣ) : K) • M g).mulVec v = ((χ g : Kˣ) : K) • (M g).mulVec v
  exact Matrix.smul_mulVec _ _ _
end GlobalTheory.CrysFromGTwo

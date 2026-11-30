-- Prove2me | solution 1 for Formalism.MainNotions.N.isClosed_det_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:32:57.51445+00:00
-- url     : https://prove2.me/submissions/7ed57643-e180-4283-b639-2760029f7cbd

import Definitions.hex_ae.hex_d2.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseLin
import Definitions.hex_bb.hex_c5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_GaloisConditionFiveExtraOf
import Definitions.hex_74.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CoefficientCompatibilityOf
import Definitions.hex_da.hex_20.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ResidualIrreducibleOfTheorem
import Definitions.hex_d6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_SemisimpleDecompositionOf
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open NumberField IsDedekindDomain
namespace Formalism.MainNotions.N
theorem _root_.solution {Γ A : Type} [TopologicalSpace Γ] [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [T2Space A] {n r : ℕ} {ι : Type} (s : Finset ι) (M : Γ → Matrix (Fin n) (Fin n) A)
    (N' : Γ → Matrix (Fin r) (Fin r) A) (χ : ι → Γ → A) (hM : Continuous M) (hN : Continuous N')
    (hχ : ∀ j, Continuous (χ j)) (c : A) :
    IsClosed {g | (Matrix.scalar (Fin n) c - M g).det =
      (Matrix.scalar (Fin r) c - N' g).det * ∏ j ∈ s, (c - χ j g)} := by
  refine isClosed_eq ?_ ?_
  · exact (continuous_const.sub hM).matrix_det
  · exact (continuous_const.sub hN).matrix_det.mul
      (continuous_finset_prod _ fun j _ => continuous_const.sub (hχ j))
end Formalism.MainNotions.N

-- Prove2me | solution 1 for UpperTheory.V.Pr.Thick.th_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T21:02:16.875013+00:00
-- url     : https://prove2.me/submissions/612a8337-b6dd-47c4-a236-831ae57c430e

import Definitions.hex_09.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_UniversalOrdinaryDeterminantRing
import Definitions.hex_c5.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGmap
import Definitions.hex_8f.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_UnipTorsion
import Definitions.hex_8d.hex_8e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IrreducibleSpans_Burnside
import Definitions.hex_4a.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ThickAlg
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right



set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix Polynomial UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.W UpperTheory.V.CA
open UpperTheory UpperTheory.V UpperTheory.V.Pr UpperTheory.V.Pr.Thick
variable {κ K G : Type} [Field κ] [Field K] [Group G]
namespace UpperTheory.V.Pr.Thick
theorem _root_.solution {A R : Type} [CommRing A] [CommRing R] (j : A →+* R) (σ : G →* Matrix (Fin 3) (Fin 3) R)
    (hσ : ∀ g, σ g 1 0 = 0 ∧ σ g 1 2 = 0) (y : MonoidAlgebra A G) : th j σ y 1 0 = 0 ∧ th j σ y 1 2 = 0 := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha.1, ha.2, hb.1, hb.2]
  | single g a => simp [th_single, (hσ g).1, (hσ g).2]
end UpperTheory.V.Pr.Thick

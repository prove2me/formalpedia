-- Prove2me | solution 1 for UpperTheory.V.Pr.Thick.th_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T21:02:30.027251+00:00
-- url     : https://prove2.me/submissions/b020155f-3bf6-4e17-87ea-b3c83b2eebb9

import Definitions.hex_09.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_UniversalOrdinaryDeterminantRing
import Definitions.hex_c5.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGmap
import Definitions.hex_8f.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_UnipTorsion
import Definitions.hex_8d.hex_8e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IrreducibleSpans_Burnside
import Definitions.hex_4a.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ThickAlg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix Polynomial UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.W UpperTheory.V.CA
open UpperTheory UpperTheory.V UpperTheory.V.Pr UpperTheory.V.Pr.Thick
variable {n : ℕ} {A Q G : Type} [CommRing A] [CommRing Q] [Group G]
namespace UpperTheory.V.Pr.Thick
theorem _root_.solution {A' : Type} [CommRing A'] (e : A' →+* A) (f : A →+* Q) (σ : G →* Matrix (Fin n) (Fin n) Q)
    (y : MonoidAlgebra A' G) : th f σ (MonoidAlgebra.mapRingHom G e y) = th (f.comp e) σ y := by
  rw [th_apply, th_apply, ← RingHom.comp_apply, ← MonoidAlgebra.mapRingHom_comp]
end UpperTheory.V.Pr.Thick

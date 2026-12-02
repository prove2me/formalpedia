-- Prove2me | solution 1 for UpperTheory.Gal.TranscendenceTraces.map_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:25:45.893418+00:00
-- url     : https://prove2.me/submissions/4ede1851-d964-46fa-b078-d1ed8b5e69b2

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_c6.hex_1c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_WtDegConst
import Definitions.hex_0c.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_IsolateSpec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped TensorProduct
open UpperTheory UpperTheory.Gal UpperTheory.Gal.TranscendenceTraces
variable {R : Type} [CommRing R] {F G : Shv R}
namespace UpperTheory.Gal.TranscendenceTraces
theorem _root_.solution (φ : F ⟶ G) {V U : Scheme.{0}} (g : V ⟶ U) (x : Sec F U) :
    Sec.map φ (Sec.res g x) = Sec.res g (Sec.map φ x) := congrArg (fun h => h.hom x) (φ.hom.naturality g.op)
end UpperTheory.Gal.TranscendenceTraces

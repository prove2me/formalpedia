-- Prove2me | solution 1 for UpperTheory.Gal.TranscendenceTraces.Sq.To.isPullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:25:41.093289+00:00
-- url     : https://prove2.me/submissions/64edc613-463d-445e-b872-6585e17bdd70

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
namespace UpperTheory.Gal.TranscendenceTraces
namespace Sq.To
theorem _root_.solution {Z S : Scheme.{0}} {p : Z ⟶ S} {A B : Sq p} (t : A.To B) : IsPullback t.k A.r B.r t.g :=
  IsPullback.of_right (by rw [t.hv, t.hu]; exact A.pb) t.hr B.pb
end Sq.To
end UpperTheory.Gal.TranscendenceTraces

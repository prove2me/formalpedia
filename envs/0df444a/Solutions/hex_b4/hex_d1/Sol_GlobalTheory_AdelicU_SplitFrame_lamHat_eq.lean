-- Prove2me | solution 1 for GlobalTheory.AdelicU.SplitFrame.lamHat_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:42:46.823513+00:00
-- url     : https://prove2.me/submissions/51ba6728-5312-4b14-b8a2-4f7095b873ac

import Mathlib
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_e3.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemLatHatIffOfSupport
import Theorems.hex_ee.hex_4f.Thm_GlobalTheory_AdelicU_hermitianSpaceBaseLattice_eq_frameLattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.NTheta IsDedekindDomain NumberField GlobalTheory.SplitHecke
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdelicU GlobalTheory.AdelicU.SplitFrame
variable {D : D7} {e : AE D} {v : HeightOneSpectrum (𝓞 D.host.F)} {π : AE D →+* Fv D.host.F v}
namespace GlobalTheory.AdelicU.SplitFrame
theorem _root_.solution (V : HSp D) :
    LamHat V = Formalism.MainNotions.StandardLattice.latHat D.host.F D.host.E (frameLat V : Set (Fin V.rank → D.host.E)) :=
  congrArg (Formalism.MainNotions.StandardLattice.latHat D.host.F D.host.E) (hermitianSpaceBaseLattice_eq_frameLattice V)
end GlobalTheory.AdelicU.SplitFrame

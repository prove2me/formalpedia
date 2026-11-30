-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Cl.mem_Zc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:28:56.271199+00:00
-- url     : https://prove2.me/submissions/53d96740-cabb-4423-b373-6a56e200cdd2

import Definitions.hex_fb.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExc
import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl
namespace LateralTheory.CohomologicalPurity.Cl
theorem _root_.solution {R : Type} [CommRing R] {K : Cx R} {X : Scheme.{0}} {U : X.Opens} {n : ℤ} (a : Sec (K.X n) X) :
    a ∈ Zc K U n ↔ Sec.res U.ι a = 0 ∧ Sec.map (K.d n (n + 1)) a = 0 := Iff.rfl
end LateralTheory.CohomologicalPurity.Cl

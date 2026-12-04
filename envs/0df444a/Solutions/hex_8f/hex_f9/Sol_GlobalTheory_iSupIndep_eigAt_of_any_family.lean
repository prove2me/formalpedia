-- Prove2me | solution 1 for GlobalTheory.iSupIndep_eigAt_of_any_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:31:30.015759+00:00
-- url     : https://prove2.me/submissions/f57a6b8e-1cfa-44f9-bad8-c153fe2b434e

import Mathlib
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_01.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ISupIndepEigAtOfAnyFamily

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Formalism.L2.Col
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (K V I : Type) [Field K] [AddCommGroup V] [Module K V]
    (op : I → Module.End K V) : iSupIndep (eigAt op) :=
  iSupIndep.iInf (fun i (a : K) => (op i).maxGenEigenspace a)
    (fun i => Module.End.independent_maxGenEigenspace (op i))
end GlobalTheory

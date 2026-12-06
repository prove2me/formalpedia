-- Prove2me | solution 1 for GlobalTheory.GLTwoHecke.dg_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:18:16.579115+00:00
-- url     : https://prove2.me/submissions/0d255c06-096b-4456-be04-c1f187c180e9

import Mathlib
import Definitions.hex_1e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameGLTwoDecomposition
import Definitions.hex_9f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdTorusEltOne
import Definitions.hex_07.hex_2e.Def_Formalism_PeriodIntegrals_CuspInfChar
import Definitions.hex_2f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Gl2LocalToAdelicEmbedding

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.StdPar
open Formalism.UG (cT)
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.GLTwoHecke
variable {R : Type} [CommRing R]
namespace GlobalTheory.GLTwoHecke
theorem _root_.solution (a b : Rˣ) : (dg a b).1 = !![(a : R), 0; 0, (b : R)] := rfl
end GlobalTheory.GLTwoHecke

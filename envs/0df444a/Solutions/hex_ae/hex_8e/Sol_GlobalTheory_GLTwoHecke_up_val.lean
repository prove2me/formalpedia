-- Prove2me | solution 1 for GlobalTheory.GLTwoHecke.up_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:16:54.240489+00:00
-- url     : https://prove2.me/submissions/ca65afe7-8bb5-4498-8639-cf04b2e20cf4

import Mathlib
import Definitions.hex_1e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameGLTwoDecomposition
import Definitions.hex_9f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdTorusEltOne
import Definitions.hex_07.hex_2e.Def_Formalism_PeriodIntegrals_CuspInfChar
import Definitions.hex_2f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Gl2LocalToAdelicEmbedding
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up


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
theorem _root_.solution (b : R) : (up b).1 = !![1, b; 0, 1] := rfl
end GlobalTheory.GLTwoHecke

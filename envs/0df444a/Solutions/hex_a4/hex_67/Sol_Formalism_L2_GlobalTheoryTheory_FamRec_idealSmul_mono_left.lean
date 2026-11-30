-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.idealSmul_mono_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T17:21:54.788866+00:00
-- url     : https://prove2.me/submissions/032c6ff4-b618-4d82-9b4f-449465d1127d

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V]
local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 K)) K
omit [IsScalarTower (𝓞 K) K V]
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution {I J : Submodule (𝓞 K) K} (h : I ≤ J) (L : Submodule (𝓞 K) V) :
    HermitianLatticesTheory.idealSmul I L ≤ HermitianLatticesTheory.idealSmul J L := by
  refine Submodule.span_mono ?_
  rintro z ⟨a, ha, x, hx, rfl⟩
  exact ⟨a, h ha, x, hx, rfl⟩
end Formalism.L2.GlobalTheoryTheory.FamRec

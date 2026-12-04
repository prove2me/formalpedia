-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.map_mem_idealLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:31:54.849821+00:00
-- url     : https://prove2.me/submissions/f5a2f02b-1270-415f-91cf-41451c60de7c

import Mathlib
import Definitions.hex_56.hex_dc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionIso
import Definitions.hex_b4.hex_8a.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open scoped nonZeroDivisors
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
namespace GroundTheory.Global.Elliptic
theorem _root_.solution {I : FractionalIdeal (𝓞 K)⁰ K} {x : K} (hx : x ∈ I) :
    σ x ∈ idealLattice σ I :=
  ⟨x, hx, rfl⟩
end GroundTheory.Global.Elliptic

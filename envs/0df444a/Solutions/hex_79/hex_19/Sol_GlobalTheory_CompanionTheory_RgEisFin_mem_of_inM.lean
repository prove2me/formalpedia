-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgEisFin.mem_of_inM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:51:01.762388+00:00
-- url     : https://prove2.me/submissions/33572b25-58d8-41a7-b379-c169725f221e

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_34.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOfChiNeZero
import Theorems.hex_54.hex_ce.Thm_GlobalTheory_CompanionTheory_RgEisFin_natC_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
set_option synthInstance.maxSize 1000
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisFin
open PositivityTheory.RgEis PositivityTheory.RgEis.TF GroundTheory.Global GroundTheory.Automorphic GroundTheory.Global.IdeleGroup
variable {k : Type} [Field k] [NumberField k]
namespace GlobalTheory.CompanionTheory.RgEisFin
theorem _root_.solution {M : ℕ} {x : FiniteAdeleRing (𝓞 k) k} (hx : InM M x) : x ∈ OH k := by
  obtain ⟨b, hb, rfl⟩ := hx
  exact mul_mem (natC_mem M) hb
end GlobalTheory.CompanionTheory.RgEisFin

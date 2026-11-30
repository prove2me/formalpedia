-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgEisFin.inM_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:45:49.017036+00:00
-- url     : https://prove2.me/submissions/4827975b-e435-4efa-85a9-8d869cc51f18

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_34.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOfChiNeZero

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
theorem _root_.solution {M : ℕ} {x y : FiniteAdeleRing (𝓞 k) k} (hx : InM M x) (hy : InM M y) :
    InM M (x + y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a + b, add_mem ha hb, by ring⟩
end GlobalTheory.CompanionTheory.RgEisFin

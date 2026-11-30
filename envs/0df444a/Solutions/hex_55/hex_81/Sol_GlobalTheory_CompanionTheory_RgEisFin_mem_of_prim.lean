-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgEisFin.mem_of_prim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:08:01.223018+00:00
-- url     : https://prove2.me/submissions/7a376924-25f0-4328-8083-fa5a114efcd2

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
theorem _root_.solution {ι : Type} [Fintype ι] {v : ι → FiniteAdeleRing (𝓞 k) k} (hv : Prim v)
    {t : FiniteAdeleRing (𝓞 k) k} (h : ∀ j, t * v j ∈ OH k) : t ∈ OH k := by
  obtain ⟨c, hc, hs⟩ := hv.2
  have e : t = ∑ j, c j * (t * v j) := by
    calc t = t * ∑ j, c j * v j := by rw [hs, mul_one]
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  exact sum_mem fun j _ => mul_mem (hc j) (h j)
end GlobalTheory.CompanionTheory.RgEisFin

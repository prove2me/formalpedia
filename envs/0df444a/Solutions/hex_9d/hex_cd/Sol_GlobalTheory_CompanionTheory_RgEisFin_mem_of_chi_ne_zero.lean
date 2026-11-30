-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgEisFin.mem_of_chi_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:00:16.467703+00:00
-- url     : https://prove2.me/submissions/a32d2b37-db50-4da1-ac9f-94776f6e91a5

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_34.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOfChiNeZero
import Theorems.hex_79.hex_19.Thm_GlobalTheory_CompanionTheory_RgEisFin_mem_of_inM
import Theorems.hex_36.hex_58.Thm_GlobalTheory_CompanionTheory_RgEisFin_unit_mem
import Theorems.hex_72.hex_d8.Thm_GlobalTheory_CompanionTheory_RgEisFin_exists_of_chi_ne_zero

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
theorem _root_.solution {ω : HeckeCharacter k} {M : ℕ} {a : FiniteAdeleRing (𝓞 k) k}
    (h : chi ω M a ≠ 0) : a ∈ OH k := by
  obtain ⟨u, hu, hM⟩ := exists_of_chi_ne_zero h
  have := add_mem (mem_of_inM hM) (unit_mem hu)
  rwa [sub_add_cancel] at this
end GlobalTheory.CompanionTheory.RgEisFin

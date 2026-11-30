-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgEisFin.inM_mul_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:25:27.307179+00:00
-- url     : https://prove2.me/submissions/08deab02-c818-4c99-babe-33fb4627a4db

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_34.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOfChiNeZero
import Theorems.hex_0e.hex_12.Thm_GlobalTheory_CompanionTheory_RgEisFin_inM_sub
import Theorems.hex_d2.hex_36.Thm_GlobalTheory_CompanionTheory_RgEisFin_inM_mul
import Theorems.hex_36.hex_58.Thm_GlobalTheory_CompanionTheory_RgEisFin_unit_mem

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
theorem _root_.solution {M : ℕ} {t y : FiniteAdeleRing (𝓞 k) k} {u : (FiniteAdeleRing (𝓞 k) k)ˣ}
    (hu : u ∈ finiteIntegralUnits k) (ht : InM M (t - (u : FiniteAdeleRing (𝓞 k) k)))
    (hy : y ∈ OH k) (ht' : t ∈ OH k) : InM M (t * y) ↔ InM M y := by
  refine ⟨fun H => ?_, inM_mul ht'⟩
  have h1 : InM M (t * y - y * (t - (u : FiniteAdeleRing (𝓞 k) k))) := inM_sub H (inM_mul hy ht)
  have h2 := inM_mul (unit_mem (inv_mem hu)) h1
  have e : ((u⁻¹ : (FiniteAdeleRing (𝓞 k) k)ˣ) : FiniteAdeleRing (𝓞 k) k) *
      (t * y - y * (t - (u : FiniteAdeleRing (𝓞 k) k))) = y := by
    have : t * y - y * (t - (u : FiniteAdeleRing (𝓞 k) k)) = (u : FiniteAdeleRing (𝓞 k) k) * y := by ring
    rw [this, Units.inv_mul_cancel_left]
  rwa [e] at h2
end GlobalTheory.CompanionTheory.RgEisFin

-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LFSupp.valuation_le_of_mem_valBall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:05:20.59736+00:00
-- url     : https://prove2.me/submissions/095115bd-6f36-4c90-a959-fe1ea843c4b3

import Mathlib
import Definitions.hex_20.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_SSmoothW
import Definitions.hex_6f.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionSupport
import Theorems.hex_d8.hex_3c.Thm_GroundTheory_LocalField_valuation_uniformizer_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFSupp
open ValuativeRel NNReal
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.LFSupp
theorem _root_.solution {m : ℕ} {x : F}
    (hx : x ∈ valBall F (ord ((GLnLocal.uniformizer F : F) ^ m))) :
    valuation F x ≤ valuation F (GLnLocal.uniformizer F : F) ^ m := by
  have h0 : (GLnLocal.uniformizer F : F) ≠ 0 := fun h =>
    GLnLocal.valuation_uniformizer_ne_zero F (by rw [h, map_zero])
  obtain ⟨y, rfl⟩ := exists_mul_of_mem_valBall (pow_ne_zero m h0) hx
  rw [map_mul, map_pow]
  exact mul_le_of_le_one_right' ((Valuation.mem_integer_iff _ _).mp y.2)
end GlobalTheory.CompanionTheory.LFSupp

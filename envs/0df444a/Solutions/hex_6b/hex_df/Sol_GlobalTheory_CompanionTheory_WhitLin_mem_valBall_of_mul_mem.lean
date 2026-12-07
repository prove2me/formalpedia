-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WhitLin.mem_valBall_of_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:06:50.296311+00:00
-- url     : https://prove2.me/submissions/9e377bee-ded2-4c68-a6a0-12c4a1673255

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_f1.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLinearity
import Theorems.hex_6c.hex_2f.Thm_GroundTheory_LocalField_ord_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2 GodementSectionLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitLin
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.WhitLin
theorem _root_.solution {h x : F} (hh : h ≠ 0) {M : ℤ} (hx : h * x ∈ valBall F M) :
    x ∈ valBall F (M - ord h) := by
  by_cases h0 : x = 0
  · rw [h0]; exact zero_mem _
  · rw [mem_valBall_iff_le_ord h0]
    rw [mem_valBall_iff_le_ord (mul_ne_zero hh h0), ord_mul hh h0] at hx
    omega
end GlobalTheory.CompanionTheory.WhitLin

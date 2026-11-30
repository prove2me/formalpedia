-- Prove2me | solution 1 for GlobalTheory.SplitFlip.exists_translates_eq_primFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:18:48.803444+00:00
-- url     : https://prove2.me/submissions/5cb10637-9cd1-4901-93e3-a79788c51ace

import Mathlib
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_32.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslatesEqPrimFrameLat
import Theorems.hex_77.hex_b5.Thm_GlobalTheory_SplitFlip_prod_primFactor_ne_zero
import Theorems.hex_69.hex_12.Thm_GlobalTheory_SplitFlip_exists_translates_eq_primFrame_lat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix
noncomputable section
open GlobalTheory GlobalTheory.SplitFlip
open GlobalTheory.SplitWeil
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {D : Type*}
variable [Fintype D] [DecidableEq D]
namespace GlobalTheory.SplitFlip
theorem _root_.solution {ϖ : kˣ} (hϖ : IsUnif ϖ) (ν α : kˣ →* ℂˣ) (a' : ℕ) :
    ∃ z : GL (Fin a') k →₀ ℂ,
      (z.sum fun g c => c • omB ν α g 1 ((matLat (Fin a') (stdLat k D) : Set (Matrix (Fin a') D k)).indicator 1)) =
        {Y : Matrix (Fin a') D k | IsPrimFrame (stdLat k D) Y}.indicator 1 ∧
      (z.sum fun _ c => c) = ∏ i ∈ Finset.range a',
        (1 - (resCard k : ℂ) ^ i * ((ν ϖ : ℂ) * (resCard k : ℂ) ^ (-(Fintype.card D : ℂ) / 2))) ∧
      (‖(ν ϖ : ℂ)‖ = 1 → (a' : ℝ) - 1 < (Fintype.card D : ℝ) / 2 → (z.sum fun _ c => c) ≠ 0) := by
  obtain ⟨z, h1, h2⟩ := exists_translates_eq_primFrame_lat hϖ ν α (stdLat k D) a'
  exact ⟨z, h1, h2, fun hν h => h2 ▸ prod_primFactor_ne_zero hν h⟩
end GlobalTheory.SplitFlip

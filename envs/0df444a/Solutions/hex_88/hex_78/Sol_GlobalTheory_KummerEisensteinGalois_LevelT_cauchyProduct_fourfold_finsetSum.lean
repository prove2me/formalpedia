-- Prove2me | solution 1 for GlobalTheory.KummerEisensteinGalois.LevelT.cauchyProduct_fourfold_finsetSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:47:07.425813+00:00
-- url     : https://prove2.me/submissions/c4a4f2ff-5cad-496f-a62c-57288c9c0f63

import Mathlib
import Definitions.hex_25.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PieceEqPieceT
import Definitions.hex_5d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EePosFalseDvd
import Definitions.hex_ca.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedEisensteinFxSumRowLiftsDistributionStatement
import Definitions.hex_43.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumGl2FirstColumnUnitSetSuccFibreStatement
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_1e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisensteinPieceUnitSetLevelSuccEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
open GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.KummerEisensteinGalois GlobalTheory.KummerEisensteinGalois.LevelT
namespace GlobalTheory.KummerEisensteinGalois.LevelT
theorem _root_.solution {K : Type} [Field K] {α : Type} (s₁ s₂ s₃ s₄ : Finset α) (f g : α → α → ℕ → K) (r : ℕ) :
    ∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, ∑ d ∈ s₄, cmul (f a b) (g c d) r =
      cmul (fun i => ∑ a ∈ s₁, ∑ b ∈ s₂, f a b i) (fun i => ∑ c ∈ s₃, ∑ d ∈ s₄, g c d i) r := by
  unfold cmul
  simp_rw [Finset.sum_comm (s := s₄) (t := range (r + 1))]
  simp_rw [Finset.sum_comm (s := s₃) (t := range (r + 1))]
  simp_rw [Finset.sum_comm (s := s₂) (t := range (r + 1))]
  simp_rw [Finset.sum_comm (s := s₁) (t := range (r + 1))]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]; refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]; refine sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]; refine sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
end GlobalTheory.KummerEisensteinGalois.LevelT

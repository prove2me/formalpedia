-- Prove2me | solution 1 for PositivityTheory.ThKEst.exists_common
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:34:19.130797+00:00
-- url     : https://prove2.me/submissions/885ced24-0a80-4b76-bb6f-670b5e8ae966

import Definitions.hex_02.hex_42.Def_Development_WeilBound_ThetaLifts_FrameEstimates_HodgeTateFromSandwich
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_f3.hex_6f.Def_Development_WeilBound_ThetaLifts_FrameEstimates_ThickFrames

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {n d : ℕ} {X : Spc F E n} {W : Spc F E d} {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W}
  {r s r' s' : ℕ}
namespace PositivityTheory.ThKEst
theorem _root_.solution {G ι : Type} [Fintype ι] (w : G → ℝ) (hw : ∀ g, 1 ≤ w g) {Y : Type} (π : Y → G) (a : ι → Y → ℝ)
    (ha : ∀ i, ∃ (C : ℝ) (k : ℕ), ∀ y, a i y ≤ C * w (π y) ^ k) : ∃ (C : ℝ) (k : ℕ), ∀ y, ∑ i, a i y ≤ C * w (π y) ^ k := by
  choose C k hC using ha
  refine ⟨∑ i, |C i|, ∑ i, k i, fun y => ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : 1 ≤ w (π y) := hw _
  have h2 : w (π y) ^ k i ≤ w (π y) ^ (∑ j, k j) :=
    pow_le_pow_right₀ h1 (Finset.single_le_sum (fun j _ => Nat.zero_le (k j)) (Finset.mem_univ i))
  have h3 : 0 ≤ w (π y) ^ k i := pow_nonneg (by linarith) _
  calc a i y ≤ C i * w (π y) ^ k i := hC i y
    _ ≤ |C i| * w (π y) ^ k i := mul_le_mul_of_nonneg_right (le_abs_self _) h3
    _ ≤ |C i| * w (π y) ^ (∑ j, k j) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
end PositivityTheory.ThKEst

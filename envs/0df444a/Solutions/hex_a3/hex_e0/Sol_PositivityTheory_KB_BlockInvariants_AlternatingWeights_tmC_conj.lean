-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.AlternatingWeights.tmC_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:47:54.252647+00:00
-- url     : https://prove2.me/submissions/f942ed3e-69fb-455e-8d7e-00e69f2ac2a8

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_22.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_Weights
import Theorems.hex_c8.hex_2f.Thm_PositivityTheory_KB_BlockInvariants_AlternatingWeights_tmC_pos
import Theorems.hex_ca.hex_40.Thm_PositivityTheory_KB_BlockInvariants_AlternatingWeights_tmC_neg
import Theorems.hex_fc.hex_50.Thm_PositivityTheory_KB_BlockInvariants_AlternatingWeights_cyc_move
import Theorems.hex_32.hex_81.Thm_PositivityTheory_KB_BlockInvariants_AlternatingWeights_mat_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open scoped Kronecker
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
open PositivityTheory.KB.BlockInvariants.AlternatingWeights
variable {L : Type} [Field L] [NumberField L]
namespace PositivityTheory.KB.BlockInvariants.AlternatingWeights
theorem _root_.solution {N q : ℕ} (σ : Equiv.Perm (Fin q)) (w : Fin q → InfinitePlace L) (u : Gp L N)
    (hu : actL u (one L N).1 = (one L N).1) (Y : Fin q → HS L N) :
    tmC σ w (fun i => actL u (Y i)) = tmC σ w Y := by
  by_cases hw : ∀ i, w (σ i) = w i
  · rw [tmC_pos hw, tmC_pos hw]
    simp only [mat_actL]
    set V : InfinitePlace L → Matrix (Fin N) (Fin N) ℂ := fun v => (((u v)⁻¹ : GL (Fin N) ℂ) : Matrix _ _ ℂ)
    have hV : ∀ v, V v * (V v)ᴴ = 1 := by
      intro v
      have h2 := congrArg (fun h => mat h v) hu
      rw [mat_actL, mat_one, Matrix.mul_one] at h2
      exact mul_eq_one_comm.1 h2
    have := cyc_move σ (fun i => (V (w i))ᴴ * mat (Y i) (w i)) (fun i => V (w i))
    rw [this]
    refine Finset.sum_congr rfl fun a _ => Finset.prod_congr rfl fun i _ => ?_
    have hwi : w (σ⁻¹ i) = w i := by
      exact (by simpa using hw (σ⁻¹ i) : w i = w (σ⁻¹ i)).symm
    rw [hwi, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  · rw [tmC_neg hw, tmC_neg hw]
end PositivityTheory.KB.BlockInvariants.AlternatingWeights

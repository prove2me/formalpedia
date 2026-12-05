-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SiegelFrame.ParStab.mul_eq_of_low_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:49:20.288606+00:00
-- url     : https://prove2.me/submissions/77fe019d-a4eb-44d6-9b0d-b9b2ce27e9a5

import Definitions.hex_b0.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousFrameEquivSymm
import Definitions.hex_b1.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicIffFrameParabolic
import Theorems.hex_9a.hex_0c.Thm_GlobalTheory_CompanionTheory_SiegelFrame_ParStab_mul_firstCols
import Theorems.hex_d5.hex_f7.Thm_GlobalTheory_CompanionTheory_SiegelFrame_ParStab_firstCols_mul_apply_inl
import Theorems.hex_a1.hex_02.Thm_GlobalTheory_CompanionTheory_SiegelFrame_ParStab_firstCols_mul_apply_inr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.RgEis GlobalTheory.CompanionTheory.SiegelFrame
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelFrame GlobalTheory.CompanionTheory.SiegelFrame.ParStab
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.SiegelFrame.ParStab
theorem _root_.solution {g : Matrix (ι ⊕ ι) (ι ⊕ ι) R} (h : ∀ i j, g (Sum.inr i) (Sum.inl j) = 0) :
    g * firstCols R ι = firstCols R ι * g.toBlocks₁₁ := by
  ext r j
  rcases r with i | i
  · rw [firstCols_mul_apply_inl, mul_firstCols]; rfl
  · rw [firstCols_mul_apply_inr, mul_firstCols]; exact h i j
end GlobalTheory.CompanionTheory.SiegelFrame.ParStab

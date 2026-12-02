-- Prove2me | solution 1 for GlobalTheory.UnipMean.exists_dualPair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:36:23.114527+00:00
-- url     : https://prove2.me/submissions/a91bbe42-e65e-4b15-b84a-8891069b4138

import Mathlib
import Definitions.hex_5e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisOApplyZero
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_36.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjEqZeroOfSymplO
import Theorems.hex_07.hex_0b.Thm_GlobalTheory_AutFunCompare_exists_dual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UnipMean
variable {D : D7} (W : HSp D) {s : ℕ}
variable {W}
namespace GlobalTheory.UnipMean
theorem _root_.solution {C : Matrix (Fin W.rank) (Fin s) D.host.E} (hC : IsIsoFrame W C) :
    ∃ C' L B, IsDualPair W C C' L B := by
  obtain ⟨L, h1, h2⟩ := GlobalTheory.AutFunCompare.exists_dual D.sp.cm W C hC.2.1 hC.2.2
  have hG := gram_isUnit_det W
  have h3 : Cᴴ * W.gram * C = 0 := hC.2.2
  have h2' : L * W.gram⁻¹ * Lᴴ = 0 := h2
  refine ⟨W.gram⁻¹ * Lᴴ, L, Cᴴ * W.gram, rfl, ?_, h1, ?_, h3, ?_⟩
  · rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hG, Matrix.one_mul]
  · rw [← Matrix.mul_assoc]; exact h2'
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc W.gram, Matrix.mul_nonsing_inv _ hG, Matrix.one_mul,
      ← Matrix.conjTranspose_mul, h1, Matrix.conjTranspose_one]
end GlobalTheory.UnipMean

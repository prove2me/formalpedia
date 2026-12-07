-- Prove2me | solution 1 for GlobalTheory.MixPer.Decomp.gram_mt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T20:52:05.248358+00:00
-- url     : https://prove2.me/submissions/2d7acc17-923e-483f-a920-a773da0b63bd

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Theorems.hex_54.hex_ee.Thm_GlobalTheory_AutFunCompare_adj_mul
import Theorems.hex_11.hex_9a.Thm_GlobalTheory_FockCompare_IsCart_adj_mul
import Theorems.hex_b8.hex_de.Thm_GlobalTheory_MixModel_adj_mul
import Theorems.hex_a6.hex_e7.Thm_GlobalTheory_MixModel_mt_unitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.adj_mul



set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MixPer GlobalTheory.MixPer.Decomp
variable {D : D7} {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ)
namespace GlobalTheory.MixPer.Decomp
theorem _root_.solution (g : GA D S) {k l : ℕ} (X : Mx D S.rank k) (Y : Mx D S.rank l) :
    adj (mt S g ⬝ X) ⬝ (gA S ⬝ (mt S g ⬝ Y)) = adj X ⬝ (gA S ⬝ Y) := by
  rw [adj_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (gA S) _ Y, ← Matrix.mul_assoc (adj (mt S g)),
    GlobalTheory.MixModel.mt_unitary]
end GlobalTheory.MixPer.Decomp

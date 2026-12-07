-- Prove2me | solution 1 for GlobalTheory.MixPer.Decomp.k2t
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T20:57:08.693781+00:00
-- url     : https://prove2.me/submissions/90816f91-71f3-4568-9933-a540fe0f80e6

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Theorems.hex_85.hex_b6.Thm_GlobalTheory_MixPer_Decomp_uc1
import Theorems.hex_9d.hex_b9.Thm_GlobalTheory_BesselChar_mt_mul
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_82.hex_00.Thm_GlobalTheory_MixModel_HypDec_levi_jX
import Theorems.hex_05.hex_8f.Thm_GlobalTheory_MixModel_HypDec_nB_j0
import Theorems.hex_28.hex_80.Thm_GlobalTheory_MixModel_HypDec_wittDecomp_levi_inclAnisotropic
import Theorems.hex_f3.hex_07.Thm_GlobalTheory_MixModel_mt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MixPer GlobalTheory.MixPer.Decomp
variable {D : D7} {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ)
namespace GlobalTheory.MixPer.Decomp
theorem _root_.solution (n : GA D S) (u : GL (Fin ρ) (AE D)) (B : Mx D ρ S₀.rank) (hB : mt S n ⬝ d.j0 = d.j0 + d.jX ⬝ B) :
    mt S (d.levi u * d.nB ((u⁻¹).1 ⬝ B)) ⬝ d.j0 = mt S n ⬝ d.j0 := by
  rw [GlobalTheory.MixModel.mt_mul, Matrix.mul_assoc, d.nB_j0, hB, Matrix.mul_add, d.wittDecomp_levi_inclAnisotropic, cancel₂ (d.levi_jX u),
      Matrix.mul_assoc d.jX, uc1]
end GlobalTheory.MixPer.Decomp

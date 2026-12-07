-- Prove2me | solution 1 for GlobalTheory.MixPer.ptT_nB_mul_nC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T20:49:19.902291+00:00
-- url     : https://prove2.me/submissions/f8ac3efd-79b2-4a48-a34a-72c381fef975

import Mathlib
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Definitions.hex_ec.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsUnitriGlEquiv
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Theorems.hex_9d.hex_b9.Thm_GlobalTheory_BesselChar_mt_mul
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_2f.hex_f2.Thm_GlobalTheory_MixModel_HypDec_incAdj_apply
import Theorems.hex_c2.hex_52.Thm_GlobalTheory_MixModel_HypDec_nB_inv
import Theorems.hex_6d.hex_49.Thm_GlobalTheory_MixModel_HypDec_nC_inv
import Theorems.hex_b0.hex_e7.Thm_GlobalTheory_MixModel_HypDec_nC_mul_nB
import Theorems.hex_5c.hex_3c.Thm_GlobalTheory_MixModel_HypDec_wittDecomp_projAnisotropic_unipotentMixed
import Theorems.hex_1f.hex_c9.Thm_GlobalTheory_MixModel_HypDec_wittDecomp_projAnisotropic_unipotentSkew
import Theorems.hex_f3.hex_07.Thm_GlobalTheory_MixModel_mt_mul
import Theorems.hex_ca.hex_df.Thm_GlobalTheory_MixModel_plus_neg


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
open GlobalTheory.BesselChar (superSum)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MixPer
variable {D : D7}
variable (ψ : AddChar (AF D.host.F) ℂ) {T T₀ : HSp D} {ρ : ℕ} (d : HypDec T T₀ ρ) (S : HSp D) (y : Mx D S.rank ρ)
namespace GlobalTheory.MixPer
theorem _root_.solution (b : Mx D ρ T₀.rank) (c : skewA D ρ) :
    ptT d S y (d.nB b * d.nC c) = plus T₀ b ⬝ (incA D (-D.host.xi0⁻¹) • (adj y ⬝ gA S)) := by
  rw [ptT, ← d.nC_mul_nB, _root_.mul_inv_rev, d.nB_inv, d.nC_inv, ← d.nC_mul_nB, mt_mul, Matrix.mul_assoc,
    cancel₂ (d.wittDecomp_projAnisotropic_unipotentSkew _), cancel₂ (d.wittDecomp_projAnisotropic_unipotentMixed _), d.incAdj_apply, d.incY_apply, Matrix.sub_mul, cancel₂ d.p0_jY,
    Matrix.mul_assoc, cancel₂ d.pY_jY, Matrix.zero_mul, Matrix.one_mul, plus_neg, Matrix.neg_mul, zero_sub, neg_neg]
end GlobalTheory.MixPer

-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConvMat.mLev_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:28:32.100292+00:00
-- url     : https://prove2.me/submissions/856da703-371d-4b68-8a08-f90d8b489c8a

import Mathlib
import Definitions.hex_d3.hex_b1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LeviOf
import Definitions.hex_1f.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCosetSumCompact
import Definitions.hex_d3.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermLocallyConstant
import Definitions.hex_b5.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HintConstMulSum
import Definitions.hex_4d.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFamInf
import Definitions.hex_03.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelIndexNeZeroOfIsOpen
import Definitions.hex_e5.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLevelSubgroupProperties
import Definitions.hex_7d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralLeviConstantTerm
import Definitions.hex_9b.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermConvolutionHecke
import Theorems.hex_ad.hex_41.Thm_GlobalTheory_CompanionTheory_ConvMat_mLev_open
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_14.hex_2e.Thm_GlobalTheory_CompanionTheory_IwLevels_isCompact_KGL
import Theorems.hex_c4.hex_dc.Thm_GlobalTheory_CompanionTheory_SplitConvHecke_relIndex_ne_zero_of_isOpen
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_38.hex_f0.Thm_GlobalTheory_TwTrLin_relIndex_ne_zero_of_isOpen
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcN.F2
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConvMat
open scoped Pointwise
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n a b : ℕ}
namespace GlobalTheory.CompanionTheory.ConvMat
theorem _root_.solution (h : a + b = n) (w : Pl E) (K' : Subgroup (GLw n w)) (hKo : IsOpen (K' : Set (GLw n w))) :
    (mLev h w K').relIndex ((GlobalTheory.LFun.KGL w a).prod (GlobalTheory.LFun.KGL w b)) ≠ 0 := by
  refine GlobalTheory.CompanionTheory.SplitConvHecke.relIndex_ne_zero_of_isOpen _ _ (mLev_open h w K' hKo) ?_
  rw [Subgroup.coe_prod]
  exact (GlobalTheory.CompanionTheory.IwLevels.isCompact_KGL w a).prod (GlobalTheory.CompanionTheory.IwLevels.isCompact_KGL w b)
end GlobalTheory.CompanionTheory.ConvMat

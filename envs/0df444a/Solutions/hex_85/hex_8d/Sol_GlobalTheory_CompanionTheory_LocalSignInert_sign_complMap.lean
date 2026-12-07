-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocalSignInert.sign_complMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:42:41.001883+00:00
-- url     : https://prove2.me/submissions/d78d63d2-51a0-4709-90a2-e4295119d97b

import Mathlib
import Definitions.hex_b6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CTUnitsLeft
import Definitions.hex_32.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonsplitCentraliserNormElement
import Definitions.hex_28.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetGramRatOneNeZero
import Definitions.hex_6e.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLemmas_ToComplBijective
import Definitions.hex_5c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramKernelSignNonsplitBaseChangeEq
import Definitions.hex_e1.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormSignatureRealisation
import Definitions.hex_4e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinprodNonsplitSignTotallyPositiveEqOne
import Definitions.hex_f1.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCyclicVectorOfSeparable
import Definitions.hex_73.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHermitianClassFirst
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_a5.hex_02.Thm_GlobalTheory_LFun_isUnram_iff
import Theorems.hex_cb.hex_9e.Thm_GlobalTheory_LFun_valued_complMap
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_de.hex_a5.Thm_GlobalTheory_TotPosSign_eta_inert
import Theorems.hex_85.hex_73.Thm_GlobalTheory_TotPosSign_isUnram_of_unr
import Theorems.hex_2e.hex_55.Thm_GlobalTheory_TotPosSign_neg_one_zpow_cast
import Theorems.hex_23.hex_4e.Thm_GlobalTheory_TotPosSign_not_isSplit_under
import Theorems.hex_87.hex_75.Thm_GlobalTheory_TotPosSign_ordL_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.UnitaryClasses
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.IndefiniteRowSideFullHecke.SelfReciprocalLocalField PositivityTheory.BCUSide.HermitianLocalForms
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocalSignInert
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.CompanionTheory.LocalSignInert
theorem _root_.solution (hU : Unr E) (w : Pl E) (hw : ¬ IsSplitAt w) (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
    (hv : w.under (𝓞 (maximalRealSubfield E)) = v) (a : (v.adicCompletion (maximalRealSubfield E))ˣ) :
    (-1 : ℂ) ^ ordL (GlobalTheory.LFun.complMap hv (a : v.adicCompletion (maximalRealSubfield E))) =
      ((GlobalTheory.QuadSymbol.eta (maximalRealSubfield E) E (v.adicCompletion (maximalRealSubfield E)) a : ℤ) : ℂ) := by
  subst hv
  rw [GlobalTheory.TotPosSign.eta_inert (GlobalTheory.TotPosSign.not_isSplit_under hw) (GlobalTheory.TotPosSign.isUnram_of_unr hU _),
    GlobalTheory.TotPosSign.neg_one_zpow_cast]
  congr 1
  refine GlobalTheory.TotPosSign.ordL_congr ?_
  have e := GlobalTheory.LFun.valued_complMap (F := maximalRealSubfield E) (E := E) (w := w) rfl
    (a := (a : (w.under (𝓞 (maximalRealSubfield E))).adicCompletion (maximalRealSubfield E))) a.ne_zero
  rw [GlobalTheory.LFun.isUnram_iff.1 (GlobalTheory.TotPosSign.isUnram_of_unr hU _) w rfl, pow_one] at e
  exact e
end GlobalTheory.CompanionTheory.LocalSignInert

-- Prove2me | solution 1 for MainStatements.WeightKernel.archZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T15:18:10.311427+00:00
-- url     : https://prove2.me/submissions/4abe5861-4128-44bc-bb12-c7af1b50fe0d

import Definitions.hex_43.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_ArchUnimod
import Definitions.hex_67.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicTermsVanish
import Definitions.hex_06.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCyclicOfFiniteQuotient
import Definitions.hex_0b.hex_a1.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_PArchZero
import Theorems.hex_76.hex_1b.Thm_MainStatements_WeightKernel_PArchZero_integrableOn_class
import Theorems.hex_82.hex_62.Thm_MainStatements_WeightKernel_PArchZero_integral_class_eq_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_6d.hex_0e.Thm_GlobalTheory_IwSplitFrame_ff
import Theorems.hex_da.hex_22.Thm_GlobalTheory_Orb_continuous_of_mem_ccAd
import Theorems.hex_4c.hex_23.Thm_GlobalTheory_Orb_tensor_mem_ccAd
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_4e.hex_02.Thm_GlobalTheory_SplitTorusZero_rat_mem_GQ
import Theorems.hex_97.hex_9c.Thm_GlobalTheory_SplitTorusZero_summable_class


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData NoFixed)
open GlobalTheory.TrMult GlobalTheory.TruncKer
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
set_option maxHeartbeats 1000000
open MainStatements.WeightKernel.PArchZero
namespace MainStatements.WeightKernel
theorem _root_.solution : BumpOn → Weight → Vanish → FDRight → ArchGroup → ArchUnimod → MainStatements.RegularCuspidalTrace.RegClassInt →
    ArchZero := by
  intro hB hW hV hFD hG hU hR
  unfold ArchZero
  intro D V μ _ _ fa ff hfa hff hcusp γ hγ w μw _ ds _ _ horb
  unfold GlobalTheory.IndefiniteRowSideFullHecke.NonFieldTypeVanishingAlt.ZeroClause
  intro 𝓕 h𝓕
  have hf : tensor D.sp.cm.sig V.gram fa ff ∈ CcGA V := tensor_mem_ccAd hfa hff
  have h1 := fun x => GlobalTheory.SplitTorusZero.summable_class (continuous_of_mem_ccAd hf).2 (GlobalTheory.SplitTorusZero.rat_mem_GQ γ) x
  have h2 := integrableOn_class hR μ hf (hcusp fa hfa) γ hγ h𝓕
  have h3 := integral_class_eq_zero hB hW hV hFD hG hU hR μ fa ff hfa hff hcusp γ hγ w μw ds horb h𝓕
  exact ⟨h1, h2, h3⟩
end MainStatements.WeightKernel

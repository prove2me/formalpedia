-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.theorem_K2_of_pair_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:58:45.828615+00:00
-- url     : https://prove2.me/submissions/5914e81f-ba59-438e-87c3-ab622a53a02b

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_c5.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ProductLValuesPolynomialBound
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Theorems.hex_36.hex_59.Thm_Formalism_MainNotions_BridgeLemma_kernel_second_part_of_pair_bound
import Theorems.hex_ba.hex_54.Thm_Formalism_MainNotions_BridgeLemma_kernel_third_part_of_relevant_case

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Cnt
variable {eps : ℝ} (Fm : FamP eps)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (X : TermTie D) (Gv : GaugeVol D)
    (C' Cl Cg cb Cu cT CT C0 Cθ C1 cq Cq CH CM : ℝ)
    (hB : NonGenericAndKTwoTheorems.admitted D large₂ X Gv C' Cl Cg cb Cu cT CT C0 Cθ C1 cq Cq CH CM →
      NonGenericAndKTwoTheorems.KTwoHypotheses D large₂ C' Cl Cg cb Cu cT CT C0 → (∀ u, TheoremK2PairBound D u) ∧ RelevantZeroTermsVanish D) :
    NonGenericAndKTwoTheorems.NonIdentityTermSummabilityOfAdmissible D large₂ X Gv C' Cl Cg cb Cu cT CT C0 Cθ C1 cq Cq CH CM := fun hA =>
  ⟨kernel_second_part_of_pair_bound D large₂ _ _ _ _ _ _ _ _ hA.1 hA.2.1 (fun hH => (hB hA hH).1),
    kernel_third_part_of_relevant_case D large₂ _ _ _ _ _ _ _ _ hA.2.2.2.1 (fun hH => (hB hA hH).2)⟩
end Formalism.MainNotions.BridgeLemma

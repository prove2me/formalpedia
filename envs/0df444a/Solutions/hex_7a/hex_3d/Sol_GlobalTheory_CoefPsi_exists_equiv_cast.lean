-- Prove2me | solution 1 for GlobalTheory.CoefPsi.exists_equiv_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:21:09.608599+00:00
-- url     : https://prove2.me/submissions/8676e421-da43-472e-b671-f8fbeef3ce49

import Mathlib
import Definitions.hex_b5.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasurePreservingMulRight
import Definitions.hex_b0.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqBotOrTopOfTensor
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_d3.hex_31.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelPlusSubgroup
import Definitions.hex_48.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousCoeffBlockAct
import Definitions.hex_c9.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeadingMinorsWeightVectorEqTensorExtremalVectors
import Definitions.hex_a2.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChiGridHighestWeightEqCompactChainParameter
import Definitions.hex_37.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfFockSSelf
import Theorems.hex_6e.hex_4b.Thm_GlobalTheory_CoefPsi_exists_equiv
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_55.hex_1b.Thm_Formalism_LogVandermondeBounds_product_first_zeroth_parts_exists_equiv
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_c3.hex_89.Thm_GlobalTheory_HolDict_TransvGroup_exists_equiv
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_f7.hex_3f.Thm_GlobalTheory_Mem_CovolTransport_exists_equiv
import Theorems.hex_ee.hex_5d.Thm_GlobalTheory_Mem_InfGroup_exists_equiv
import Theorems.hex_95.hex_e6.Thm_GlobalTheory_ThetaAct_exists_equiv
import Theorems.hex_08.hex_4d.Thm_GlobalTheory_WeilTieCompare_exists_equiv
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries
open scoped Matrix
open GlobalTheory GlobalTheory.CoefPsi
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CoefPsi
theorem _root_.solution (n n' : ℕ) (h : n = n') (lam : ι → ℕ → ℤ) (lam' : ι → DomWeight n')
    (hl : ∀ τ (i : Fin n'), (lam' τ).w i = lam τ i) :
    ∃ A : weylSub n lam ≃ₗ[ℂ] Module.Dual ℂ (Formalism.L2.DIV.VV ℂ lam'), ∀ (g : UG ι n) (F : weylSub n lam),
      A (weylRep n lam g F) =
        A F ∘ₗ Formalism.L2.DIV.rhoK lam'
          (invTrK (fun τ => GlobalTheory.Branching.unitaryIncl n' (GlobalTheory.RowReal.castU h (g τ))))⁻¹ := by
  subst h
  obtain ⟨A, hA⟩ := exists_equiv n lam lam' hl
  exact ⟨A, fun g F => hA g F⟩
end GlobalTheory.CoefPsi

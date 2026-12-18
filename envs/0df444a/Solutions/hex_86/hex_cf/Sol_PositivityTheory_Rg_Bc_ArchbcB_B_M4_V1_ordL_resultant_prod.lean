-- Prove2me | solution 1 for PositivityTheory.Rg.Bc.ArchbcB.B.M4.V1.ordL_resultant_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:03:40.484554+00:00
-- url     : https://prove2.me/submissions/dc9a7ba1-77d6-40ba-bfd4-6ddd07b1a413

import Mathlib
import Definitions.hex_cf.hex_de.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_OneCoset
import Definitions.hex_84.hex_03.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_InertDeltaFirstCaseEqPower
import Theorems.hex_92.hex_25.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_V1_ordL_prod
import Theorems.hex_b9.hex_1f.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_V1_ordL_sub_of_ne
import Theorems.hex_a2.hex_b3.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_V1_resultant_prod_X_sub_C
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Bc PositivityTheory.Rg.Bc.ArchbcB PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.Bc.ArchbcB.B.M4
open PositivityTheory.Rg.Bc.ArchbcB.B.M4.V1
namespace PositivityTheory.Rg.Bc.ArchbcB.B.M4.V1
theorem _root_.solution {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {a b : ℕ}
    (u : Fin a → L) (v : Fin b → L) (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0)
    (h : ∀ i j, ordL (u i) ≠ ordL (v j)) :
    ordL (resultant (∏ i, (X - C (u i))) (∏ j, (X - C (v j)))) =
      ∑ i, ∑ j, min (ordL (u i)) (ordL (v j)) := by
  have hne : ∀ i j, u i - v j ≠ 0 := fun i j hij => h i j (by rw [sub_eq_zero.mp hij])
  rw [resultant_prod_X_sub_C, ordL_prod _ _ fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => hne i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ordL_prod _ _ fun j _ => hne i j]
  exact Finset.sum_congr rfl fun j _ => ordL_sub_of_ne (hu i) (hv j) (h i j)
end PositivityTheory.Rg.Bc.ArchbcB.B.M4.V1

-- Prove2me | solution 1 for GlobalTheory.Honda.heightTwo_unitTwist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:30:39.205684+00:00
-- url     : https://prove2.me/submissions/55d130d5-2d67-4ee4-afa8-fbaa28814ece

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_5d.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsHondaTypeEvenFrobeniusPowersStatement
import Definitions.hex_64.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeightTwoHondaTypeFirstCoeffNormEqOneStatement
import Definitions.hex_91.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HondaTypeReductionToOneTermStatement
import Definitions.hex_a0.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsUnitSolutionTwistedFrobeniusSquareStatement
import Definitions.hex_d3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HondaFunctionalEquationOneTermTypeStatement
import Definitions.hex_64.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeightTwoFormalGroupUnramifiedMultiplier
import Theorems.hex_8b.hex_0a.Thm_Formalism_ELL_FormalGroupPointsTorsion_two_le
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_38.hex_6b.Thm_GlobalTheory_T_exists_hondaType_evenFrobeniusPowers
import Theorems.hex_18.hex_59.Thm_GlobalTheory_T_exists_unit_solution_twisted_frobenius_square
import Theorems.hex_5d.hex_03.Thm_GlobalTheory_T_height_two_hondaType_first_coeff_norm_eq_one
import Theorems.hex_29.hex_d3.Thm_GlobalTheory_T_hondaType_reduction_to_one_term
import Theorems.hex_e7.hex_e1.Thm_GlobalTheory_T_honda_functional_equation_one_term_type


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM
open GlobalTheory GlobalTheory.Honda
namespace GlobalTheory.Honda
theorem _root_.solution : ∀ (K : Type) [NormedField K] [IsUltrametricDist K] [CharZero K] [CompleteSpace K]
    (l : ℕ) (σ : K →+* K), Unr K l σ → ResAlg K → ∀ (f e : K⟦X⟧), IntLog f e → ∀ w : K,
    CoefLe 1 (Formalism.L2.Th1.C.mulBy f e w) → σ (σ w) = w → ‖σ w - w‖ = 1 →
    (∃ n, n ≤ l ^ 2 ∧ ‖coeff n (Formalism.L2.Th1.C.mulBy f e (l : K))‖ = 1) →
    ∃ ε : K, ‖ε‖ = 1 ∧ CoefLe 1 (e.subst (C ε * ltLog K l)) := by
  intro K _ _ _ _ l σ hU hR f e hI w hw hσw hw1 hht
  obtain ⟨c, hc1, hc⟩ := GlobalTheory.T.exists_hondaType_evenFrobeniusPowers K l σ hU f e hI w hw hσw hw1
  have hc0 : ‖c 0‖ = 1 := GlobalTheory.T.height_two_hondaType_first_coeff_norm_eq_one K l σ hU f e hI c hc1 hc hht
  have hq : 2 ≤ l ^ 2 := by
    have h2 : 2 ≤ l := hU.1.two_le
    nlinarith
  have hτ : ∀ x, ‖(σ ^ 2) x‖ = ‖x‖ := by
    intro x
    rw [pow_two, RingHom.mul_def, RingHom.comp_apply, hU.2.2.2.2.1, hU.2.2.2.2.1]
  obtain ⟨c', hc'1, hc'⟩ := GlobalTheory.T.hondaType_reduction_to_one_term K l (l ^ 2) (σ ^ 2) hq hU.2.2.1 hτ f hI.1.1 c hc1 hc0 hc
  obtain ⟨ε, hε1, hε⟩ := GlobalTheory.T.exists_unit_solution_twisted_frobenius_square K l σ hU hR c' hc'1
  exact ⟨ε, hε1, GlobalTheory.T.honda_functional_equation_one_term_type K l σ hU f e hI.1 c' ε hε1 hε hc'⟩
end GlobalTheory.Honda

-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_pairNum_mul_pairSum_e0ebaef49096
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:47:31.292591+00:00
-- url     : https://prove2.me/submissions/069c10c3-6060-4d90-bb7c-eb83096c0c7d

import Mathlib
import Definitions.hex_fd.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCut
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_34.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairCocycle
import Definitions.hex_48.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumSectionCut
import Definitions.hex_13.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutTools
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_19.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_classList_length_of_mem_support_fe70f044d187
import Theorems.hex_17.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_classNum_X_mul_1d7d9425b04c
import Theorems.hex_0e.hex_80.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_congr_support_91fd1ac27180
import Theorems.hex_db.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_vNumL_add_of_ratDiv_ne_zero_3d7a72c557d0
import Theorems.hex_f1.hex_6a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_vNumL_perm_2f982afad210
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial GenericProjClosureDivisor
noncomputable section
variable {K : Type} [DecidableEq K] {ι : K → Type} {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O]
variable [Fintype K] [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.NumbersDVR
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) {P : Ideal (MRing ι O)} {e : ℕ} (hP : IsModelOver P (e + 1))
    {r : ℕ} (z z' : Fin r → K → ℤ) (fs gs : Fin r → MRing ι O)
    (hD : ∀ i, IsVerticalDivisor P ϖ (z i - z' i) (fs i) (gs i)) (a b : Fin r) {t : ℕ}
    {Bs : Fin r → MvPolynomial (Fin r ⊕ Fin r) ℤ} (hBs : ∀ i, (Bs i).IsHomogeneous t) (Q : List (K → ℤ))
    (hQ : e ≤ t + Q.length) :
    pairNum P z z' fs gs (fun i => (X (Sum.inr a) + X (Sum.inr b)) * Bs i) Q =
      pairNum P z z' fs gs Bs ((z' a + z' b) :: Q) := by
  unfold pairNum
  refine Finset.sum_congr rfl fun i _ => cycEval_congr_support fun W hW => ?_
  dsimp only
  rw [add_mul, classNum_add_poly, classNum_X_mul, classNum_X_mul, ← Finset.sum_add_distrib]
  unfold classNum
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have hlen : e ≤ (classList (Sum.elim z z') μ ++ Q).length := by
    rw [List.length_append, classList_length_of_mem_support _ (hBs i) hμ]
    exact hQ
  rw [vNumL_perm W List.perm_middle, vNumL_add_of_ratDiv_ne_zero hϖ hP (hD i) hW _ _ _ hlen]
  simp only [Sum.elim_inr]
  ring
end GroundTheory.Heights₂.Heights.NumbersDVR

-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SectionNorm_finiteTwists_degree_form_of_first_195c60833ee5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T22:59:38.20378+00:00
-- url     : https://prove2.me/submissions/81885cf1-cbc7-403f-946a-f641ece0095f

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_37.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_AddBlockEquivSymmChartRingMap
import Definitions.hex_a1.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsChartFormsIffIsFormSystem
import Definitions.hex_42.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_FiniteTwistsDegreeFormOfFirst
import Theorems.hex_21.hex_59.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SectionNorm_evalCone_liftOld_6c9ccf548a2b
import Theorems.hex_87.hex_09.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SectionNorm_evalCone_newCoord_mul_10dc4e7ccd2b
import Theorems.hex_59.hex_02.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_AddBlockEq_addBlockEquiv_symm_conePoints_cdac442ac8de
import Theorems.hex_7c.hex_92.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_AddBlockEq_addBlockEquiv_symm_extIdeal_4417b5eee830


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.SectionNorm
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {P : ArithVariety n}
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.SectionNorm
theorem _root_.solution
    (hL : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (P : ArithVariety n)
      (D : _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockData P) (G : ChartForms D) (Γ : GenSystem P) (N : HermLine n), N.deg = D.deg →
        ∃ B : HermLine D.dims, B.deg = D.degB ∧ B.metric = hB G Γ N)
    (h : GroundTheory.Heights₂.Heights.SectionNorm.Statement) :
    GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.SectionNorm.Statement := by
  intro ι _ _ n P D G Γ N hN
  refine ⟨hL ι n P D G Γ N hN, fun c j hnot w hw hz ↦ ?_⟩
  have hext : (AddBlockData.toObjects D).extIdeal = D.ext := AddBlockEq.addBlockEquiv_symm_extIdeal D
  have hpts : (AddBlockData.toObjects D).extPoints = conePoints D.ext ℂ :=
    AddBlockEq.addBlockEquiv_symm_conePoints D
  have h1 := h ι n P (AddBlockData.toObjects D) N hN G.d G.g G.isFormSystem Γ.r Γ.f Γ.δ
    Γ.isHomogGenerators c j (by rw [hext]; exact hnot) w (by rw [hpts]; exact hw) hz
  erw [evalCone_newCoord_mul, evalCone_liftOld] at h1
  rw [norm_mul, div_div] at h1
  exact h1
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.SectionNorm

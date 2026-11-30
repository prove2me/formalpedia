-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_JoinDivCycle_isRelevant_map_rename_iff_b15921005f33
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:01:05.104319+00:00
-- url     : https://prove2.me/submissions/c0b743b3-5833-4cc4-8458-db735c435fb4

import Mathlib
import Definitions.hex_22.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsJoinDivCycle
import Definitions.hex_58.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPolynomialLocalizedLength
import Definitions.hex_ad.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PExistsUniqueRelabel
import Definitions.hex_7b.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PJoinDivCycle
import Theorems.hex_f7.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_JoinDivCycle_mem_map_rename_iff_529c143d9157
import Theorems.hex_0e.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_JoinDivCycle_rename_mem_map_rename_iff_8e800919efe0
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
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
open MvPolynomial
open IndefiniteRowSideFullHecke.NumbersDVR.Bundles (ptIdx liftVar)
noncomputable section
open GroundTheory.Heights₂.Heights.NumbersDVR.JoinDivCycle
variable {R : Type} [CommRing R] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
local notation "ψ" => joinPolyEquiv (R := R) (ι := ι)
local notation "ε" => rename (R := R) (liftVar (ι := ι) ptIdx)
namespace GroundTheory.Heights₂.Heights.NumbersDVR.JoinDivCycle
theorem _root_.solution (Q : Ideal (MRing ι R)) (hQ : Q ≠ ⊤) :
    ReciprocityTheory.ChartRestriction.G.Geo.IsRelevant (Q.map ε) ↔ ReciprocityTheory.ChartRestriction.G.Geo.IsRelevant Q := by
  constructor
  · intro h k
    obtain ⟨i, hi⟩ := h (.inl k)
    refine ⟨i, fun hx => hi ?_⟩
    have hX : (X ⟨.inl k, i⟩ : MvPolynomial (Σ k : K ⊕ Unit, Sum.elim ι ptIdx k) R) = ε (X ⟨k, i⟩) := by
      simp [liftVar]
    rw [hX]
    exact Ideal.mem_map_of_mem _ hx
  · intro h k
    rcases k with k | u
    · obtain ⟨i, hi⟩ := h k
      refine ⟨i, fun hx => hi ?_⟩
      rw [← rename_mem_map_rename_iff Q]
      simpa [liftVar] using hx
    · refine ⟨(0 : Fin 1), fun hx => hQ ?_⟩
      rw [mem_map_rename_iff] at hx
      have hX : joinPolyEquiv (R := R) (ι := ι)
          (X ⟨.inr u, (0 : Fin 1)⟩ : MvPolynomial (Σ k : K ⊕ Unit, Sum.elim ι ptIdx k) R) = Polynomial.X := by
        cases u
        simp [joinPolyEquiv, joinIdxEquiv, optionEquivLeft_X_none]
      rw [hX, Ideal.mem_map_C_iff] at hx
      have h1 := hx 1
      rw [Polynomial.coeff_X_one] at h1
      exact (Ideal.eq_top_iff_one Q).mpr h1
end GroundTheory.Heights₂.Heights.NumbersDVR.JoinDivCycle

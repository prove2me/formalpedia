-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberRelabel_pairNum_map_fac5ddb4c812
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:23:38.498225+00:00
-- url     : https://prove2.me/submissions/8be57be9-cda6-4ad6-9138-f1f144e972e0

import Mathlib
import Definitions.hex_f7.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsPairNumberRelabel
import Definitions.hex_7a.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_IntNumRelabel
import Definitions.hex_b0.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PRenameMultiHomog
import Definitions.hex_b5.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PRenameMultiProjPrime
import Definitions.hex_ad.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PExistsUniqueRelabel
import Definitions.hex_f5.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumberRelabel
import Theorems.hex_e4.hex_12.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberRelabel_idealEquiv_apply_ed453f3bd221
import Theorems.hex_ca.hex_49.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberRelabel_ratDiv_map_1d4220fd8eb5
import Theorems.hex_77.hex_44.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberRelabel_classNum_map_fc925925eead
import Theorems.hex_37.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_idealEquiv_apply_240b37bfc4da
import Theorems.hex_f9.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_ratDiv_map_64803beba3bf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.NumbersDVR.PairNumberRelabel
variable {K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂] {ι₁ : K₁ → Type} {ι₂ : K₂ → Type}
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  (e : K₁ ≃ K₂) (σ : (Σ k, ι₁ k) ≃ (Σ k, ι₂ k))
namespace GroundTheory.Heights₂.Heights.NumbersDVR.PairNumberRelabel
theorem _root_.solution (hσ : ∀ v, (σ v).1 = e v.1) (P : Ideal (MRing ι₁ O)) {n : ℕ}
    (x x' : Fin n → K₂ → ℤ) (f g : Fin n → MRing ι₁ O)
    (Gs : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℤ) (Q : List (K₂ → ℤ)) :
    pairNum (P.map (ren (R := O) σ : MRing ι₁ O →+* MRing ι₂ O)) x x' (fun i => rename σ (f i))
        (fun i => rename σ (g i)) Gs Q =
      pairNum P (fun i => x i ∘ e) (fun i => x' i ∘ e) f g Gs (Q.map (· ∘ e)) := by
  have hcls : (fun s => Sum.elim x x' s ∘ e) =
      Sum.elim (fun i => x i ∘ e) (fun i => x' i ∘ e) := by
    funext s
    cases s <;> rfl
  unfold pairNum
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold cycEval
  rw [← finsum_comp_equiv (idealEquiv (R := O) σ)]
  refine finsum_congr fun W => ?_
  rw [idealEquiv_apply, ratDiv_map σ e hσ]
  beta_reduce
  rw [classNum_map e σ hσ, hcls]
end GroundTheory.Heights₂.Heights.NumbersDVR.PairNumberRelabel

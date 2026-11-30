-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagModelRootIndependence_proof_769eb4e70fef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:44:02.122103+00:00
-- url     : https://prove2.me/submissions/48189d26-eee9-42e8-98a2-7e387a4408af

import Mathlib
import Definitions.hex_df.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InhabitAlt
import Definitions.hex_3a.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InhabitBis
import Definitions.hex_b4.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFlagModelRootIndep
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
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
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle)
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IFamily IsFieldIntersection)
open IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagModelRootIndep (selfModel value_self isVertDiv_C)
namespace GroundTheory.Heights₂.Heights.NumbersDVR
namespace FlagModelRootIndependence
theorem _root_.solution (h : FlagModelValueIndependence.Statement) :
    FlagModelRootIndependence.Statement := by
  intro O _ _ _ Ω _ _ K _ ι _ x d N V _ _ E E' hW _ F₁ F₂ I₁ I₂ hI₁ hI₂ c G hsym hG hcd q L Q hQ a ha
  have hsame : IndefiniteRowSideFullHecke.NumbersDVR.Bundles.SameGeneric O x E E := fun s _ =>
    ⟨fun v hv => ⟨1, one_ne_zero, by simpa using hv⟩, fun v hv => ⟨1, one_ne_zero, by simpa using hv⟩⟩
  have hvert : ∀ l : Fin (q + 1), IndefiniteRowSideFullHecke.NumbersDVR.Bundles.IsVertDiv O (IndefiniteRowSideFullHecke.NumbersDVR.Bundles.mcIdeal O x)
      (Fin.snoc (α := fun _ => K → ℤ) L 0 l - Fin.snoc (α := fun _ => K → ℤ) L 0 l)
      (C (Fin.snoc (α := fun _ => O) (fun _ => 1) a l)) 1 := by
    intro l
    rw [sub_self]
    refine isVertDiv_C hW.2.1.1 hW.2.2.1 ?_
    induction l using Fin.lastCases with
    | last => simpa using ha
    | cast j => simp
  have hQ' : (rename Fin.castSucc Q * X (Fin.last q) : MvPolynomial (Fin (q + 1)) ℤ).IsHomogeneous
      (d + 1 - c) := by
    rw [show d + 1 - c = d - c + 1 by omega]
    exact (hQ.rename_isHomogeneous).mul (isHomogeneous_X ℤ (Fin.last q))
  have key := h O Ω K ι x d N V E E hW hsame (selfModel F₁) (selfModel F₂) I₁ I₂ hI₁ hI₂ G hsym (q + 1)
    (Fin.snoc (α := fun _ => K → ℤ) L 0) (Fin.snoc (α := fun _ => K → ℤ) L 0)
    (fun l => C (Fin.snoc (α := fun _ => O) (fun _ => 1) a l)) (fun _ => 1) hvert c
    (rename Fin.castSucc Q * X (Fin.last q)) (by omega) hG hQ'
  exact (value_self F₁ I₁ G L Q a).symm.trans (key.trans (value_self F₂ I₂ G L Q a))
end FlagModelRootIndependence
end GroundTheory.Heights₂.Heights.NumbersDVR

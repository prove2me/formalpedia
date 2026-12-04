-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_stepAt_2f672b1f83fc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:32:37.194428+00:00
-- url     : https://prove2.me/submissions/b4ba6648-6b17-4dd3-98c2-d3b336e46453

import Mathlib
import Definitions.hex_0c.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PRecQOfRecursion
import Definitions.hex_90.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PRecursion
import Definitions.hex_f1.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_ContinuousHermNormGroup
import Definitions.hex_fa.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PBaseChangeAvoid
import Definitions.hex_3e.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_Imports
import Definitions.hex_44.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PChowHeightRecQ
import Theorems.hex_c0.hex_00.Thm_P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_eq_chowHeight_7d8a7848fa01
import Theorems.hex_3d.hex_12.Thm_P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_rec_8058e49c93af
import Theorems.hex_cc.hex_04.Thm_P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_integralAt_eq_1ea3ac1d397c
import Theorems.hex_bc.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_IsMultiHomog_specFirst_e9679426b5b5
import Theorems.hex_f9.hex_af.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_isMultiHomog_of_isChowForm_129f76209172
import Theorems.hex_0a.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_RecQOfRecursion_ne_zero_of_isChowFormCycle_98bd857a68c7
import Theorems.hex_84.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_VerticalPartGauss_isChowForm_genericIdeal_bbb2eb08edc5
import Theorems.hex_5b.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_VerticalPartGauss_isProjPrime_genericIdeal_2708c8f68489
import Theorems.hex_bf.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_VerticalPartGauss_linForm_not_mem_genericIdeal_6fe79e6359ca


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
noncomputable section
open GroundTheory.Heights₂.Heights.ChowHeightRecQ
open MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar IsHorizontal divSupp multAt geoNum charOf arInt)
variable {n : ℕ}
namespace GroundTheory.Heights₂.Heights.ChowHeightRecQ
theorem _root_.solution (hSV : ChowFormSectionVertical.Statement) (hA : MahlerSection.Statement)
    (hB : ChowFormBaseChange.Statement) (hAv : BaseChangeAvoid.Statement) (hSec : ChowFormSection.Statement)
    (hV : ObjectsChow.VertPartEq.Statement) (hC : ComplexFibreCycle.Statement)
    (hI : ConeIntegralPts.Statement) (S : Matrix (Fin n) (Fin n) ℂ) (hS : IsUnit S)
    {e δ : ℕ} {P : Ideal (MRing (PBlk n))} {f : MvPolynomial (Fin (e + 1) × Fin n) ℚ} {u : Fin n → ℤ}
    (hP : IsArithVar P (e + 1))
    (hf : ReciprocityTheory.ChartRestriction.G.Geo.IsChowForm (Int.castRingHom ℂ) (IndefiniteRowSideFullHecke.ArithBezout.finIdeal P) e δ
      (map (Rat.castHom ℂ) f))
    (hu : IndefiniteRowSideFullHecke.ArithBezout.linForm u ∉ P) :
    IndefiniteRowSideFullHecke.ArithBezout.chowHeight S f δ =
                              chowHtAt (ObjectsHeight.ofPointMatrix S hS) e δ (specFirst f fun j => (u j : ℚ)) +
                                (IndefiniteRowSideFullHecke.ArithBezout.vertPart P e (IndefiniteRowSideFullHecke.ArithBezout.linForm u) -
                                  arInt P (IndefiniteRowSideFullHecke.ArithBezout.linForm u) (IndefiniteRowSideFullHecke.ArithBezout.hermLine S hS)
                                    (fun _ : Fin e => IndefiniteRowSideFullHecke.ArithBezout.hermLine S hS)) ∧
      IsChowFormCycle (divCycle (ObjectsChow.genericIdeal P) fun j => (u j : ℚ)) e
        (specFirst f fun j => (u j : ℚ)) := by
  have hprime := VerticalPartGauss.isProjPrime_genericIdeal hP
  have hfA := VerticalPartGauss.isChowForm_genericIdeal hP hf
  have huA := VerticalPartGauss.linForm_not_mem_genericIdeal hP hu
  have hcyc := hSec ℚ n e (ObjectsChow.genericIdeal P) f _ hprime hfA huA
  have hcast : ∀ j, (((u j : ℤ) : 𝓞 ℚ) : ℚ) = (u j : ℚ) := fun j => by simp
  have key := chowHtAt_rec hSV hA hB hAv (ObjectsHeight.ofPointMatrix S hS) (u := fun j => ((u j : ℤ) : 𝓞 ℚ))
    hprime hfA (ObjectsChow.isMultiHomog_of_isChowForm hf) (by simp only [hcast]; exact huA)
  simp only [hcast] at key
  refine ⟨?_, hcyc⟩
  rw [← chowHtAt_eq_chowHeight S hS f, key, hV n e P u hP hu,
    integralAt_eq hC hI S hS hP hf (RecQOfRecursion.ne_zero_of_isChowFormCycle hcyc)]
end GroundTheory.Heights₂.Heights.ChowHeightRecQ

-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatNoetherFrame_rank_eq_78d6d9be5d6e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:59:06.443324+00:00
-- url     : https://prove2.me/submissions/24320da0-666d-4814-a675-5a3504938abc

import Mathlib
import Definitions.hex_8e.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRatNoetherFrame
import Definitions.hex_e8.hex_8e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodA
import Definitions.hex_8e.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodB
import Definitions.hex_0b.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodE
import Definitions.hex_8d.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStB
import Definitions.hex_d6.hex_f6.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IntToRat
import Definitions.hex_2e.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRatNoetherFrame
import Theorems.hex_05.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatNoetherFrame_ringKrullDim_coneRing_rat_43a4220e540f
import Theorems.hex_37.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatNoetherFrame_ringKrullDim_mvPolynomial_rat_9722056f63a0
import Theorems.hex_e7.hex_82.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatNoetherFrame_intOver_coneMap_45f12db1ef2e
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_97.hex_b7.Thm_P2M_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_ringKrullDim_le_of_isIntegral__578cfa688125
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_7b.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isIntegralElem_of_comp
import Theorems.hex_b3.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_Geo_le_ringKrullDim_of_isIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.RatNoetherFrame
variable {Ω : Type} [Field Ω] [CharZero Ω] {J : Type}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.RatNoetherFrame
theorem _root_.solution {κ : Type} [Fintype κ] (x : Ix κ → Ω) (D : ℕ)
    (h : IsArithVar (ι := GlobalTheory κ) (coordIdeal ℤ x) (D + 1)) {r : ℕ} (L : Fin r → Ix κ → ℚ)
    (hind : AlgebraicIndependent ℚ (forms (fun j => Polynomial.C (x j) * Polynomial.X) L))
    (hint : ∀ t, IntOver ℚ (forms (fun j => Polynomial.C (x j) * Polynomial.X) L)
      (Polynomial.C (x t) * Polynomial.X)) :
    r = D + 1 := by
  set w := forms (fun j => Polynomial.C (x j) * Polynomial.X) L with hw
  let ψ : MvPolynomial (Fin r) ℚ →ₐ[ℚ] MvPolynomial (Ix κ) ℚ := aeval fun k => ∑ t, L k t • X t
  let g : MvPolynomial (Fin r) ℚ →ₐ[ℚ] (coneMap ℚ x).range := (coneMap ℚ x).rangeRestrict.comp ψ
  have hval : ((coneMap ℚ x).range.val).comp g = aeval w := by
    apply MvPolynomial.algHom_ext
    intro k
    rw [aeval_X]
    change coneMap ℚ x (ψ (X k)) = w k
    simp [ψ, hw, forms, coneMap]
  have hvalx : ∀ p, ((g p : (coneMap ℚ x).range) : Polynomial Ω) = aeval w p := fun p => by
    rw [← hval]
    rfl
  have hinj : Function.Injective g := by
    intro a b hab
    exact hind (by rw [← hvalx, ← hvalx, hab])
  have hcomp : ((coneMap ℚ x).range.val : (coneMap ℚ x).range →+* Polynomial Ω).comp
      (g : MvPolynomial (Fin r) ℚ →+* (coneMap ℚ x).range) =
      (aeval w : MvPolynomial (Fin r) ℚ →ₐ[ℚ] Polynomial Ω) :=
    RingHom.ext fun p => hvalx p
  have hintg : (g : MvPolynomial (Fin r) ℚ →+* (coneMap ℚ x).range).IsIntegral := by
    intro s
    obtain ⟨q, hq⟩ := s.2
    apply isIntegralElem_of_comp (g : MvPolynomial (Fin r) ℚ →+* (coneMap ℚ x).range)
      ((coneMap ℚ x).range.val : (coneMap ℚ x).range →+* Polynomial Ω) Subtype.val_injective
    rw [hcomp]
    change IntOver ℚ w (s : Polynomial Ω)
    rw [← hq]
    exact intOver_coneMap x w hint q
  have hdim := ringKrullDim_coneRing_rat x D h
  have h1 : (r : WithBot ℕ∞) ≤ ringKrullDim (coneMap ℚ x).range :=
    le_ringKrullDim_of_isIntegral _ hintg hinj r (ringKrullDim_mvPolynomial_rat r).ge
  have h2 : ringKrullDim (coneMap ℚ x).range ≤ (r : WithBot ℕ∞) := by
    let _ := (g : MvPolynomial (Fin r) ℚ →+* (coneMap ℚ x).range).toAlgebra
    have : Algebra.IsIntegral (MvPolynomial (Fin r) ℚ) (coneMap ℚ x).range := ⟨hintg⟩
    rw [← ringKrullDim_mvPolynomial_rat r]
    exact ringKrullDim_le_of_isIntegral'
  rw [hdim] at h1 h2
  have h3 : ((D + 1 : ℕ) : WithBot ℕ∞) = (r : WithBot ℕ∞) := le_antisymm h2 h1
  exact_mod_cast h3.symm
end GroundTheory.Heights₂.Heights.HilbertSamuel.RatNoetherFrame

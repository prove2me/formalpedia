-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocInChart_coeff_eval__C_mul_X_fst_39b680f3c55e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:06:23.238936+00:00
-- url     : https://prove2.me/submissions/09ef6587-6d0d-436f-9d7b-6588130d1aff

import Mathlib
import Definitions.hex_40.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpOverLocFiniteCut
import Definitions.hex_99.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpModel
import Definitions.hex_6d.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHomLocRingMem
import Definitions.hex_50.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocInChart
import Theorems.hex_bd.hex_57.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocInChart_weight_blockWeight_42496746cefa
import Theorems.hex_ad.hex_51.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_weightedHomogeneousComponent_monomial__48ac7adff2ee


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
universe u
open GroundTheory.Heights₂.Heights.NumbersDVR.BlowUpOverLocInChart
variable {R : Type*} [CommRing R] {κ : Type*} [DecidableEq κ] {E : κ → Type*}
namespace GroundTheory.Heights₂.Heights.NumbersDVR.BlowUpOverLocInChart
theorem _root_.solution {B : Type*} [CommRing B] (f : R →+* B) (a : (Σ o, E o) → B)
    (p : MvPolynomial (Σ o, E o) R) (e : κ →₀ ℕ) :
    coeff e (eval₂ (C.comp f) (fun v => C (a v) * X v.1) p) =
      eval₂ f a (weightedHomogeneousComponent (blockWeight E) ⇑e p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    have hX : (monomial (d.mapDomain Sigma.fst) (1 : B) : MvPolynomial κ B) =
        d.prod fun v n => (X v.1 : MvPolynomial κ B) ^ n := by
      rw [← rename_monomial, monomial_eq, C_1, one_mul, map_finsuppProd]
      simp [rename_X]
    have hC : (C (d.prod fun v n => a v ^ n) : MvPolynomial κ B) = d.prod fun v n => C (a v) ^ n := by
      rw [map_finsuppProd]
      simp
    have h : eval₂ (C.comp f) (fun v => C (a v) * X v.1) (monomial d c) =
        C (eval₂ f a (monomial d c)) * monomial (d.mapDomain Sigma.fst) 1 := by
      rw [eval₂_monomial, eval₂_monomial, hX, map_mul, hC]
      simp only [mul_pow, Finsupp.prod_mul, RingHom.coe_comp, Function.comp_apply]
      ring
    rw [h, coeff_C_mul, coeff_monomial, weightedHomogeneousComponent_monomial', weight_blockWeight]
    by_cases hd : d.mapDomain Sigma.fst = e
    · subst hd
      simp
    · rw [if_neg hd, if_neg (fun h => hd (DFunLike.coe_injective h)), mul_zero, eval₂_zero]
  | add p q hp hq => simp only [eval₂_add, map_add, coeff_add, hp, hq]
end GroundTheory.Heights₂.Heights.NumbersDVR.BlowUpOverLocInChart

-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NormalModelPlace_isUnit_of_isUnit_curveToPoint_c89ccab9d608
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:21:40.03616+00:00
-- url     : https://prove2.me/submissions/ae7d1d7c-6f62-4f4e-befe-a3b6a48d05b7

import Mathlib
import Definitions.hex_b6.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StNormalModelPlace
import Definitions.hex_b2.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PNormalModelPlace
import Theorems.hex_63.hex_10.Thm_P2M_GroundTheory_Heights__Heights_NormalModelPlace_not_isUnit_mk_of_mem_maximalIdeal_e8ca2533531e
import Theorems.hex_02.hex_36.Thm_P2M_GroundTheory_Heights__Heights_NormalModelPlace_isPrime_map_normalModel_ac8191fa341d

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
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.NormalModelPlace
variable {n : ℕ} {J : Ideal (MvPolynomial (Fin n) ℂ)} (M : IndefiniteRowSideFullHecke.ComplexSets.NormalModel J) (w : Fin n ⊕ Fin M.m → ℂ)
namespace GroundTheory.Heights₂.Heights.NormalModelPlace
theorem _root_.solution (hw : w ∈ IndefiniteRowSideFullHecke.ComplexSets.zeroSetIn M.ideal)
    (x : curveLocalRing J (IndefiniteRowSideFullHecke.ComplexSets.firstCoords w)) (hx : IsUnit (curveToPoint M w x)) : IsUnit x := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective
    (RingHom.ker (eval (IndefiniteRowSideFullHecke.ComplexSets.firstCoords w) : MvPolynomial (Fin n) ℂ →+* ℂ)).primeCompl y
  by_cases ha : a ∈ RingHom.ker (eval (IndefiniteRowSideFullHecke.ComplexSets.firstCoords w) : MvPolynomial (Fin n) ℂ →+* ℂ)
  · exfalso
    have hx' : IsUnit (Ideal.Quotient.mk (M.ideal.map (algebraMap (MvPolynomial (Fin n ⊕ Fin M.m) ℂ)
        (Localization.AtPrime (RingHom.ker (eval w : MvPolynomial (Fin n ⊕ Fin M.m) ℂ →+* ℂ)))))
        (toPointLocalization M w (IsLocalization.mk' _ a s))) := hx
    rw [toPointLocalization, IsLocalization.map_mk'] at hx'
    refine not_isUnit_mk_of_mem_maximalIdeal (isPrime_map_normalModel M w hw).ne_top ?_ hx'
    refine (IsLocalization.AtPrime.mk'_mem_maximal_iff
      (Localization.AtPrime (RingHom.ker (eval w : MvPolynomial (Fin n ⊕ Fin M.m) ℂ →+* ℂ))) _ _ _).2 ?_
    change rename Sum.inl a ∈ RingHom.ker (eval w : MvPolynomial (Fin n ⊕ Fin M.m) ℂ →+* ℂ)
    rw [RingHom.mem_ker, eval_rename_inl]
    exact RingHom.mem_ker.1 ha
  · exact ((IsLocalization.AtPrime.isUnit_mk'_iff _ _ a s).2 ha).map _
end GroundTheory.Heights₂.Heights.NormalModelPlace

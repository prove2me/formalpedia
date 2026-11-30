-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Vertical_FreeParAlgIndep_genPar_algIndep_7c92d0181ec3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T05:22:52.832811+00:00
-- url     : https://prove2.me/submissions/3b7f0ce9-e550-4e36-b077-1750e2454dba

import Mathlib
import Definitions.hex_42.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_StatementsFreeParAlgIndep
import Definitions.hex_be.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_PFreeParAlgIndep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Vertical
open MvPolynomial Cardinal
noncomputable section
open GroundTheory.Heights₂.Heights.Vertical.FreeParAlgIndep
namespace GroundTheory.Heights₂.Heights.Vertical.FreeParAlgIndep
theorem _root_.solution (k : Type*) [Field k] (e n : ℕ) :
    AlgebraicIndependent k (genPar k e n) := by
  have hinj : Function.Injective (IsScalarTower.toAlgHom k (MvPolynomial (Par e n) k)
      (GenParField k e n)) :=
    IsFractionRing.injective (MvPolynomial (Par e n) k) (GenParField k e n)
  have h := (MvPolynomial.algebraicIndependent_X (Par e n) k).map' hinj
  have hc : (⇑(IsScalarTower.toAlgHom k (MvPolynomial (Par e n) k) (GenParField k e n)) ∘ X) =
      genPar k e n := by
    funext p
    simp only [Function.comp_apply, IsScalarTower.coe_toAlgHom', genPar]
  rwa [hc] at h
end GroundTheory.Heights₂.Heights.Vertical.FreeParAlgIndep

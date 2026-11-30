-- Prove2me | solution 1 for LateralTheory.E.NormPf.AffPf.aic_intClosure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:06:27.650168+00:00
-- url     : https://prove2.me/submissions/c2445c44-8ac3-44ea-9619-019b028b8c76

import Definitions.hex_97.hex_ce.Def_Development_EtaleCohomology_EtaleSheaves_IntegralNormalization_NormAICOf
import Definitions.hex_91.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_IntegralNormalization_AicSubsingleton

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.NormPf LateralTheory.E.NormPf.AffPf
namespace LateralTheory.E.NormPf.AffPf
theorem _root_.solution {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (h : GlobalTheory.EtC.AIC B) :
    GlobalTheory.EtC.AIC (integralClosure A B) := by
  intro p hp hd
  obtain ⟨a, ha⟩ := h (p.map (algebraMap (integralClosure A B) B)) (hp.map _)
    (by rwa [natDegree_map_eq_of_injective Subtype.val_injective])
  have hint : IsIntegral (integralClosure A B) a := ⟨p, hp, by rwa [eval₂_eq_eval_map]⟩
  have hA : IsIntegral A a := by
    first
    | exact hint.trans
    | exact isIntegral_trans a hint
    | exact IsIntegral.tower_top hint
  have hm : a ∈ integralClosure A B := hA
  refine ⟨⟨a, hm⟩, ?_⟩
  apply Subtype.val_injective
  have e : ((eval (⟨a, hm⟩ : integralClosure A B) p : integralClosure A B) : B) =
      eval a (p.map (algebraMap (integralClosure A B) B)) := by
    rw [Polynomial.eval_map]
    exact (Polynomial.eval₂_hom (algebraMap (integralClosure A B) B) (⟨a, hm⟩ : integralClosure A B)).symm
  rw [e, ha]
  rfl
end LateralTheory.E.NormPf.AffPf

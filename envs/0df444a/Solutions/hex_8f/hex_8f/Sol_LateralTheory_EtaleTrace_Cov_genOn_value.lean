-- Prove2me | solution 1 for LateralTheory.EtaleTrace.Cov.genOn_value
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:46:44.985461+00:00
-- url     : https://prove2.me/submissions/b6146569-63e1-4f0d-b9c0-db192a37608d

import Definitions.hex_9f.hex_bd.Def_Development_EtaleCohomology_EtaleTrace_GenOutGluePf
import Definitions.hex_93.hex_0c.Def_Development_EtaleCohomology_EtaleTrace_GenOnAgreePf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov
variable {k : Type} [Field k] {N : ℕ}
namespace LateralTheory.EtaleTrace.Cov
theorem _root_.solution {X : Scheme.{0}} [IsIntegral X] (p : X ⟶ S k) (w : Fin (N + 1) → X.functionField)
    (U : X.Opens) (πU : U.toScheme ⟶ PN k N) (hG : GenOn p w U πU) (hη : genericPoint X ∈ U)
    {n : ℕ} (hn : 0 < n) (F : MvPolynomial (Fin (N + 1)) k) (hF : F ∈ homogeneousSubmodule (Fin (N + 1)) k n)
    (hy : πU ⟨genericPoint X, hη⟩ ∈ Proj.basicOpen (homogeneousSubmodule (Fin (N + 1)) k) F)
    (m : ℕ) (g : MvPolynomial (Fin (N + 1)) k) (hg : g ∈ homogeneousSubmodule (Fin (N + 1)) k (m • n)) :
    (πU.stalkMap ⟨genericPoint X, hη⟩ ≫ inv (U.ι.stalkMap ⟨genericPoint X, hη⟩)).hom
      ((PN k N).presheaf.germ _ _ hy (Proj.awayToSection _ F (HomogeneousLocalization.Away.mk _ hF m g hg))) =
      eval₂ (kHom p) w g / eval₂ (kHom p) w F ^ m := by
  have hy' : (⟨genericPoint X, hη⟩ : U) ∈ πU ⁻¹ᵁ Proj.basicOpen _ F := hy
  obtain ⟨h1, h2⟩ := hG hη n hn F hF
  have hF0 : eval₂ (kHom p) w F ≠ 0 := h1.1 hy'
  have e := h2 m g hg hy'
  set ψ := U.ι.stalkMap ⟨genericPoint X, hη⟩
  have hinv : ∀ z, (inv ψ).hom (ψ.hom z) = z := fun z => by
    show (ψ ≫ inv ψ).hom z = z
    rw [IsIso.hom_inv_id]; rfl
  have key := Scheme.Hom.germ_stalkMap_apply πU (Proj.basicOpen _ F) ⟨genericPoint X, hη⟩ hy
    (Proj.awayToSection _ F (HomogeneousLocalization.Away.mk _ hF m g hg))
  rw [CommRingCat.hom_comp, RingHom.comp_apply, key]
  refine (eq_div_iff (G₀ := X.functionField) (pow_ne_zero _ hF0)).2 ?_
  calc _ = (inv ψ).hom (U.toScheme.presheaf.germ _ ⟨genericPoint X, hη⟩ hy' (πU.app _
          (Proj.awayToSection _ F (HomogeneousLocalization.Away.mk _ hF m g hg))) *
        ψ.hom (eval₂ (kHom p) w F) ^ m) := by rw [map_mul, map_pow, hinv]; rfl
    _ = (inv ψ).hom (ψ.hom (eval₂ (kHom p) w g)) := congrArg _ e
    _ = _ := hinv _
end LateralTheory.EtaleTrace.Cov

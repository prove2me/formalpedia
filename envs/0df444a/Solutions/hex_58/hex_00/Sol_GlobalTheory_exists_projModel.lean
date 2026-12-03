-- Prove2me | solution 1 for GlobalTheory.exists_projModel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:11:25.026597+00:00
-- url     : https://prove2.me/submissions/1575595e-ab01-4e7d-bc2e-8f0b12505482

import Mathlib
import Definitions.hex_a2.hex_b7.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHypA
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_a8.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_AlgebraMapZeroSurjective
import Theorems.hex_00.hex_3c.Thm_GlobalTheory_ProjCone_isIntegral_proj
import Theorems.hex_95.hex_ec.Thm_GlobalTheory_ProjCone_dehom_surjective
import Theorems.hex_e6.hex_69.Thm_GlobalTheory_ProjCone_dehom_X_self
import Theorems.hex_f1.hex_7b.Thm_GlobalTheory_ProjCone_dehom_eq_zero_of_mem
import Theorems.hex_6d.hex_83.Thm_GlobalTheory_ProjCone_exists_evalAway
import Theorems.hex_e2.hex_e7.Thm_GlobalTheory_ProjCone_ringKrullDim_away_le
import Theorems.hex_81.hex_20.Thm_GlobalTheory_ProjCone_isProper_toSpecC
import Theorems.hex_bc.hex_f7.Thm_GlobalTheory_ProjCone_iSup_chart
import Theorems.hex_f0.hex_d7.Thm_GlobalTheory_ProjCone_isAffineOpen_chart
import Theorems.hex_46.hex_27.Thm_GlobalTheory_ProjCone_awayEquiv_dehom_C
import Theorems.hex_01.hex_32.Thm_GlobalTheory_ProjCone_awayEquiv_dehom
import Theorems.hex_c3.hex_e5.Thm_GlobalTheory_ProjCone_basicOpen_ratio_le
import Theorems.hex_eb.hex_c2.Thm_GlobalTheory_ProjCone_ratio_overlap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory
open ProjCone
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory
theorem _root_.solution {σ : Type} [Fintype σ] (I : Ideal (MvPolynomial σ ℂ))
    (hI : I.IsHomogeneous (homogeneousSubmodule σ ℂ)) (hP : I.IsPrime) (hX : ∃ c, X c ∉ I) (g : ℕ)
    (hg : ringKrullDim (MvPolynomial σ ℂ ⧸ I) ≤ (g + 1 : ℕ)) :
    ∃ (Y : Over (Sp ℂ)) (D : σ → Y.left.Opens) (r : ∀ c, σ → Γ(Y.left, D c)),
      IsIntegral Y.left ∧ IsProper Y.hom ∧ (⨆ c, D c = ⊤) ∧ (∀ c, IsAffineOpen (D c)) ∧
      (∀ c, ringKrullDim Γ(Y.left, D c) ≤ g) ∧
      (∀ c (f : Γ(Y.left, D c)), ∃ F : MvPolynomial σ ℂ, f = eval₂ (RingHom.comp (Y.hom.appLE ⊤ _ le_top).hom
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom) (r c) F) ∧
      (∀ c, ∀ F ∈ I, eval₂ (RingHom.comp (Y.hom.appLE ⊤ (D c) le_top).hom
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom) (r c) F = 0) ∧
      (∀ c, r c c = 1) ∧
      (∀ c (p : σ → ℂ), (∀ F ∈ I, eval p F = 0) → p c ≠ 0 → ∃ e : Γ(Y.left, D c) →+* ℂ,
        (∀ a, e (constFn Y.hom (D c) a) = a) ∧ ∀ c', e (r c c') = p c' / p c) ∧
      (∀ c c', Y.left.basicOpen (r c c') ≤ D c') ∧
      (∀ c c' q, resG _ (inf_le_left : D c ⊓ D c' ≤ _) (r c q) * resG _ (inf_le_right : D c ⊓ D c' ≤ _) (r c' c) =
        resG _ (inf_le_right : D c ⊓ D c' ≤ _) (r c' q)) := by
  letI : GradedAlgebra (quotGrading I) := Classical.choice (quot_gradedAlgebra I hI)
  obtain ⟨c₀, hc₀⟩ := hX
  refine ⟨Over.mk (toSpecC I), chart I, ratio I,
    isIntegral_proj (quotGrading I) (coord_mem I c₀) one_pos (fun h => hc₀ (Ideal.Quotient.eq_zero_iff_mem.mp h)),
    isProper_toSpecC I, iSup_chart I, isAffineOpen_chart I, fun c => ?_, fun c f => ?_, fun c F hF => ?_,
    fun c => ?_, fun c p hp hc => ?_, basicOpen_ratio_le I, ratio_overlap I⟩
  · exact (ringKrullDim_eq_of_ringEquiv (awayEquiv I c)).ge.trans (ringKrullDim_away_le I hI hP c g hg)
  · obtain ⟨a, rfl⟩ := (awayEquiv I c).surjective f
    obtain ⟨F, rfl⟩ := dehom_surjective I c a
    exact ⟨F, awayEquiv_dehom I c F⟩
  · refine (awayEquiv_dehom I c F).symm.trans ?_
    rw [dehom_eq_zero_of_mem I hI c hF, map_zero]
  · have := awayEquiv_dehom I c (X c)
    rw [dehom_X_self, map_one, eval₂_X] at this
    exact this.symm
  · obtain ⟨e, he⟩ := exists_evalAway I c p hp hc
    refine ⟨e.comp (awayEquiv I c).symm.toRingHom, fun a => ?_, fun c' => ?_⟩
    · have := he (C a)
      rw [eval_C] at this
      refine Eq.trans ?_ this
      show e ((awayEquiv I c).symm (constFn (toSpecC I) (chart I c) a)) = _
      rw [← awayEquiv_dehom_C, RingEquiv.symm_apply_apply]
    · have := he (X c')
      rw [eval_X] at this
      refine Eq.trans ?_ this
      show e ((awayEquiv I c).symm (awayEquiv I c (awayRatio I c c'))) = _
      rw [RingEquiv.symm_apply_apply]
      simp only [dehom, coe_eval₂Hom, eval₂_X]
end GlobalTheory

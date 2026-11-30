-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChartChangeSheetNull_exists_poly_of_linForm_25e244713cce
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:19:04.290131+00:00
-- url     : https://prove2.me/submissions/d13551a5-d304-4c11-9a1a-13de1b673180

import Mathlib
import Definitions.hex_4d.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StChartChangeSheetNull
import Definitions.hex_14.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetOnlyNull
import Definitions.hex_fb.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PDiscriminantSheetCover
import Definitions.hex_f2.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PBadSetSmaller
import Definitions.hex_dc.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PChartChangeSheetNull
import Theorems.hex_c6.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_ChartChangeSheetNull_eval_linForm_ac5ee2b833c2
import Theorems.hex_07.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_eval_pullback_94d345000549
import Theorems.hex_29.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_MassFinite_eval_pullback_5b08183849b8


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
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
noncomputable section
open GroundTheory.Heights₂.Heights.ChartChangeSheetNull
variable {n d : ℕ}
namespace GroundTheory.Heights₂.Heights.ChartChangeSheetNull
theorem _root_.solution {J : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin d) (Fin n) ℂ}
    {u : Fin n → ℂ} (hJ : J.IsPrime) (hA : IsFiniteProjection J A) (hu : linForm u ∉ J) :
    ∃ c : MvPolynomial (Fin d) ℂ, c ≠ 0 ∧
      ∀ x ∈ zeroSet J, linEval u x = 0 → eval (A *ᵥ x) c = 0 := by
  classical
  have hv0 : Ideal.Quotient.mk J (linForm u) ≠ 0 := by
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem]; exact hu
  have hex : ∃ k, ∃ p : Polynomial (MvPolynomial (Fin d) ℂ), p.Monic ∧ p.natDegree = k ∧
      p.eval₂ (projHom J A).toRingHom (Ideal.Quotient.mk J (linForm u)) = 0 := by
    obtain ⟨p, hpm, hp⟩ := hA.finite.to_isIntegral (Ideal.Quotient.mk J (linForm u))
    exact ⟨_, p, hpm, rfl, hp⟩
  obtain ⟨p, hpm, hpk, hp⟩ := Nat.find_spec hex
  have hc0 : p.coeff 0 ≠ 0 := by
    intro h0
    obtain ⟨q, rfl⟩ := Polynomial.X_dvd_iff.2 h0
    have hqm : q.Monic := Polynomial.monic_X.of_mul_monic_left hpm
    have hdeg : (Polynomial.X * q).natDegree = q.natDegree + 1 :=
      Polynomial.natDegree_X_mul hqm.ne_zero
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_X, mul_eq_zero] at hp
    refine Nat.find_min hex (m := q.natDegree) (by omega) ⟨q, hqm, rfl, ?_⟩
    exact hp.resolve_left hv0
  have hQ : Ideal.Quotient.mk J (p.eval₂ (pullback A).toRingHom (linForm u)) = 0 := by
    rw [Polynomial.hom_eval₂]; exact hp
  have hQJ := Ideal.Quotient.eq_zero_iff_mem.1 hQ
  refine ⟨p.coeff 0, hc0, fun x hx hux => ?_⟩
  have h1 : eval x (p.eval₂ (pullback A).toRingHom (linForm u)) = 0 := hx _ hQJ
  rw [Polynomial.hom_eval₂, eval_linForm, hux, Polynomial.eval₂_at_zero] at h1
  have h2 : eval x (pullback A (p.coeff 0)) = 0 := h1
  rwa [ComplexSets.eval_pullback] at h2
end GroundTheory.Heights₂.Heights.ChartChangeSheetNull

-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.coeff_graphLift_i2comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:33:40.277874+00:00
-- url     : https://prove2.me/submissions/7c7e05b2-2442-4b3a-94ea-f9ce4fe2f4c3

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_f3.hex_bf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_EqSumMultihomogeneousComponents
import Definitions.hex_ce.hex_8f.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_FibreDimB
import Definitions.hex_d9.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GraphIdealArithmeticVarietyImage
import Theorems.hex_db.hex_d6.Thm_GlobalTheory_CompanionTheory_Ar_Giv_deg_injective
import Theorems.hex_f7.hex_4e.Thm_GlobalTheory_CompanionTheory_Ar_Giv_exists_graphLift_monomial
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_6f.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_i2comp_add
import Theorems.hex_3c.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_i2comp_of_homog
import Theorems.hex_6b.hex_38.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_i2comp_self
import Theorems.hex_3f.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_i2comp_zero
import Theorems.hex_82.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isMultiHomog_iff_coeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508



set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K₂ : Type} [Fintype K₂] {ι₂ : K₂ → Type} [∀ k, Fintype (ι₂ k)]
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution {g : (Σ k, ι₂ k) → MRing ι} {δ : K₂ → K → ℕ}
    (hg : ∀ q, IsMultiHomog (g q) (δ q.1)) (c : K ⊕ K₂ → ℕ) (F : MRing (Sum.elim ι ι₂))
    (b : K₂ →₀ ℕ) :
    coeff b (graphLift g (i2comp c F)) =
      if b = expDeg c then i2comp (baseDeg δ c) (coeff b (graphLift g F)) else 0 := by
  classical
  induction F using MvPolynomial.induction_on' with
  | add F F' hF hF' =>
    rw [i2comp_add, map_add, coeff_add, hF, hF', map_add, coeff_add]
    split_ifs
    · rw [i2comp_add]
    · simp
  | monomial m n =>
    obtain ⟨h, hh, e⟩ := exists_graphLift_monomial hg m
    have hm : IsMultiHomog (monomial m n : MRing (Sum.elim ι ι₂)) (i2bdeg m) := by
      rw [isMultiHomog_iff_coeff]
      intro m' hm'
      rw [coeff_monomial] at hm'
      by_cases e' : m = m'
      · rw [e']
      · simp [e'] at hm'
    have em : graphLift g (monomial m n) = monomial (expDeg (i2bdeg m)) (n • h) := by
      have : (monomial m n : MRing (Sum.elim ι ι₂)) = n • monomial m 1 := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [this, map_zsmul, e, smul_monomial]
    have hnh : IsMultiHomog (n • h) (baseDeg δ (i2bdeg m)) := by
      rw [isMultiHomog_iff_coeff] at hh ⊢
      intro m' hm'
      rw [coeff_smul] at hm'
      exact hh m' fun h0 => hm' (by rw [h0, smul_zero])
    rw [i2comp_of_homog hm, em, coeff_monomial]
    by_cases hd : i2bdeg m = c
    · subst hd
      rw [if_pos rfl, em, coeff_monomial]
      by_cases hb : b = expDeg (i2bdeg m)
      · subst hb
        simp only [↓reduceIte, i2comp_self hnh]
      · simp [hb, Ne.symm hb]
    · rw [if_neg hd, map_zero, coeff_zero]
      by_cases hb : b = expDeg c
      · subst hb
        rw [if_pos rfl]
        by_cases he : expDeg (i2bdeg m) = expDeg c
        · rw [if_pos he, i2comp_of_homog hnh, if_neg]
          exact fun h' => hd (deg_injective he h')
        · rw [if_neg he, i2comp_zero]
      · rw [if_neg hb]
end GlobalTheory.CompanionTheory.Ar.Giv

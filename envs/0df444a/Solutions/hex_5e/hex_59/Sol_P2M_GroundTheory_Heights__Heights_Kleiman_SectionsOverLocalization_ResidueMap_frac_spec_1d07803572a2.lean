-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ResidueMap_frac_spec_1d07803572a2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:51:13.53383+00:00
-- url     : https://prove2.me/submissions/4ebbb000-6c5b-407d-9cb3-ec6a609bbbba

import Mathlib
import Definitions.hex_9a.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestTail
import Definitions.hex_56.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsMonomialNotMem
import Definitions.hex_b0.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MConeMapOverOfIsMultiHomog
import Theorems.hex_48.hex_69.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ResidueMap_sigma_apply_114596eef329
import Theorems.hex_d9.hex_34.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbEventuallyPoly_isMultiHomog_X_410350c0267f
import Theorems.hex_85.hex_28.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_isMultiHomog_X
import Theorems.hex_39.hex_66.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_isMultiHomog_add
import Theorems.hex_fc.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_isMultiHomog_mul
import Theorems.hex_c0.hex_0c.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_isMultiHomog_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver chartRingOver)
open ReciprocityTheory.ChartRestriction.G.Geo (MRingOver IsMultiHomog)
open ReciprocityTheory.ChartRestriction.G.AI.I1 (isMultiHomog_mul isMultiHomog_add isMultiHomog_X isMultiHomog_one)
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.ResidueMap
variable {F : Type} [Field F] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] [Algebra F Ω]
variable {K' : Type} [Field K'] [Algebra F K']
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.ResidueMap
theorem _root_.solution {y : (Σ k, ι k) → Ω} {y' : (Σ k, ι k) → K'} (hle : mIdealOver F y ≤ mIdealOver F y')
    {f g : MRingOver F ι} {n : K → ℕ} (hf : IsMultiHomog f n) (hg : IsMultiHomog g n)
    (hg' : aeval y' g ≠ 0) (x : Ω) (hx : x = aeval y f / aeval y g) :
    ∃ h : x ∈ locR hle, sigma hle ⟨x, h⟩ = aeval y' f / aeval y' g :=
  ⟨⟨f, g, n, hf, hg, hg', hx⟩, (sigma_apply hle _).trans (sigmaFun_eq hle _ hf hg hg' hx)⟩
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.ResidueMap

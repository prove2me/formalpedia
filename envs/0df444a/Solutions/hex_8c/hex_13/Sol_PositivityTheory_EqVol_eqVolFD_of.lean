-- Prove2me | solution 1 for PositivityTheory.EqVol.eqVolFD_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:48:29.142135+00:00
-- url     : https://prove2.me/submissions/00bd4887-d970-4bb3-b4ec-d860ae1e46fe

import Definitions.hex_ba.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetMeasStatement
import Definitions.hex_94.hex_6f.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_IsIsotropicHermitianSetting
import Definitions.hex_1c.hex_82.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_SameUpToScalars
import Theorems.hex_a1.hex_46.Thm_PositivityTheory_EqVol_fundFor_iff
import Theorems.hex_19.hex_55.Thm_PositivityTheory_EqVol_gamma_le_u

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.EqVol
open Matrix NumberField MeasureTheory GlobalTheory.CompanionTheory.Ar.Cmp ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
  ReciprocityTheory.L2DbarEstimates
namespace PositivityTheory.EqVol
theorem _root_.solution (h1 : LevelIndexEq) (h2 : VolOfIdx) (h3 : Transport) (h4 : ScalarSwap) (h5 : ScalarsOfOrbits)
    (h6 : LevelFacts) : EqVolFD := by
  intro E _ _ _ r X X' a L L' aL' 𝔞 hΨ hp0 ha hiso hL hL' haL' hLL' hgen h𝔞 hneat hSO hSO' x x' FF FF'
    hx hx' hF hF'
  have hdetX : IsUnit X.Gm.det := isUnit_iff_ne_zero.mpr X.Gm_det
  have hdetX' : IsUnit X'.Gm.det := isUnit_iff_ne_zero.mpr X'.Gm_det
  obtain ⟨hscal, -⟩ := h6 _ E r (NumberField.IsCMField.complexConj E) X.Gm L 𝔞 hL hdetX
  obtain ⟨hscal', hconj'⟩ := h6 _ E r (NumberField.IsCMField.complexConj E) X'.Gm L' 𝔞 hL' hdetX'
  have hΓ' : conjBy a (levelGrp (ccH E) X'.Gm L' 𝔞) = levelGrp (ccH E) X.Gm aL' 𝔞 :=
    hconj' X.Gm a aL' ha hLL'
  have hlev_le : ∀ (J : Matrix (Fin r) (Fin r) E) (Λ : Submodule (𝓞 E) (Fin r → E)),
      levelGrp (ccH E) J Λ 𝔞 ≤ uGrp (ccH E) J := fun J Λ => inf_le_left
  have hs1 := h5 E r X X.Γ (levelGrp (ccH E) X.Gm L 𝔞) (gamma_le_u X) (hlev_le _ _) hSO
  have hs1' := h5 E r X' X'.Γ (levelGrp (ccH E) X'.Gm L' 𝔞) (gamma_le_u X') (hlev_le _ _) hSO'
  have hfreeX : FreeOn X X.Γ := X.Γ_free
  have hfreeX' : FreeOn X' X'.Γ := X'.Γ_free
  obtain ⟨hfree1, hfund1⟩ := h4 E r X X.Γ _ hs1 (hscal hneat) hfreeX
  obtain ⟨hfree1', hfund1'⟩ := h4 E r X' X'.Γ _ hs1' (hscal' hneat) hfreeX'
  have hF1 := hfund1 x FF ((fundFor_iff X x FF).mpr hF)
  have hF1' := hfund1' x' FF' ((fundFor_iff X' x' FF').mpr hF')
  obtain ⟨hfree2, x₂, F₂, hx₂, hF₂, hmu⟩ := h3 E r X X' a _ x' FF' hΨ hp0 ha hx' hfree1' hF1'
  rw [hΓ'] at hfree2 hF₂
  have hisoS : IsIsotropicHermitianSetting (NumberField.IsCMField.complexConj E) X.Gm := by
    refine ⟨Algebra.IsQuadraticExtension.finrank_eq_two _ _, NumberField.IsCMField.complexConj_ne_one E, ?_,
      hdetX, hiso⟩
    ext i j
    exact (X.Gm_herm i j).symm
  have hidx := h1 _ E r (NumberField.IsCMField.complexConj E) X.Gm L aL' 𝔞 hisoS hL haL' h𝔞 hneat hgen
  rw [← hmu]
  exact h2 E r X _ _ x x₂ FF F₂ (hlev_le _ _) (hlev_le _ _) hfree1 hfree2 hidx hx hx₂ hF1 hF₂
end PositivityTheory.EqVol

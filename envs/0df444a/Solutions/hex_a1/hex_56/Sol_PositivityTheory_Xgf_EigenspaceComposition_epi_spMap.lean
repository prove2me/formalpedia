-- Prove2me | solution 1 for PositivityTheory.Xgf.EigenspaceComposition.epi_spMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:31:40.116504+00:00
-- url     : https://prove2.me/submissions/afb21894-aa4e-4497-a25b-82bd6aeaa659

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_07.hex_7b.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GBridge
import Definitions.hex_f3.hex_74.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GModel
import Definitions.hex_c4.hex_94.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_FrameBCLin
import Definitions.hex_3c.hex_81.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GFrameBC
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.EigenspaceComposition
namespace PositivityTheory.Xgf.EigenspaceComposition
theorem _root_.solution {K L : Type} [Field K] [Field L] (a : K →+* L) : Epi (spMap a) := by
  constructor
  intro X g₁ g₂ h
  obtain ⟨⟨x₁, φ₁⟩, rfl⟩ := (Scheme.SpecToEquivOfField K X).symm.surjective g₁
  obtain ⟨⟨x₂, φ₂⟩, rfl⟩ := (Scheme.SpecToEquivOfField K X).symm.surjective g₂
  have h' : (Scheme.SpecToEquivOfField L X).symm ⟨x₁, φ₁ ≫ CommRingCat.ofHom a⟩ =
      (Scheme.SpecToEquivOfField L X).symm ⟨x₂, φ₂ ≫ CommRingCat.ofHom a⟩ := by
    simpa [Scheme.SpecToEquivOfField, spMap, Spec.map_comp, Category.assoc] using h
  have h'' := (Scheme.SpecToEquivOfField L X).symm.injective h'
  rw [Scheme.SpecToEquivOfField_eq_iff] at h''
  obtain ⟨e, he⟩ := h''
  dsimp only at e he
  subst e
  have hφ : φ₁ = φ₂ := by
    ext z
    have hz := congrArg (fun m => m.hom z) he
    simp at hz
    exact a.injective hz
  rw [hφ]
end PositivityTheory.Xgf.EigenspaceComposition

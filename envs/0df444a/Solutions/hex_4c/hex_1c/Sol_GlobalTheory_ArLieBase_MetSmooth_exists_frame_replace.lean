-- Prove2me | solution 1 for GlobalTheory.ArLieBase.MetSmooth.exists_frame_replace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:49:23.729225+00:00
-- url     : https://prove2.me/submissions/2a946b09-bace-4388-aa15-0d0ba6c4a6ba

import Mathlib
import Definitions.hex_36.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplitting
import Definitions.hex_fa.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineStableLieEigenspaceFrame
import Definitions.hex_81.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenMetricOnSet
import Definitions.hex_9a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjFsBasisOfUnitary
import Definitions.hex_3c.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticModelSmoothFlagHeight
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_f9.hex_c2.Thm_GlobalTheory_FrameGen_TraitBasis_basis
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArLieBase GlobalTheory.ArLieBase.MetSmooth
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CxPts
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.ShFam GlobalTheory.Toroidal GlobalTheory.VB GlobalTheory.LieMet Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
  {Dw : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H} {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H}
  {Xo : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Moduli Dw l} {c : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff l} {Oz : Type} [CommRing Oz]
  {β : Oz →+* c.F} {Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β}
namespace GlobalTheory.ArLieBase.MetSmooth
theorem _root_.solution {K : Type} [CommRing K] {φ : c.F →+* K} {x : Sp K ⟶ Z.X} (f : EigFrame Z φ x)
    (τ : E →+* ℂ) {u : Fin (Dw.mult τ) → (Sp (DualNumber K) ⟶ Z.t.G.left)} (hu : IsEigBasis Z φ x τ u) :
    ∃ g : EigFrame Z φ x, g.v τ = u := by
  classical
  have key (τ' : E →+* ℂ) : IsEigBasis Z φ x τ' (Function.update f.v τ u τ') := by
    rcases eq_or_ne τ' τ with rfl | h
    · rwa [Function.update_self]
    · rw [Function.update_of_ne h]
      exact ⟨fun i => ⟨f.tan τ' i, f.eig τ' i⟩, fun w hw => f.basis τ' w hw.1 hw.2⟩
  exact ⟨⟨Function.update f.v τ u, fun τ' i => ((key τ').1 i).1, fun τ' i => ((key τ').1 i).2,
    fun τ' w h₁ h₂ => (key τ').2 w ⟨h₁, h₂⟩⟩, Function.update_self τ u f.v⟩
end GlobalTheory.ArLieBase.MetSmooth

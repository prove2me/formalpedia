-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Gaga.val_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:56:11.230763+00:00
-- url     : https://prove2.me/submissions/4b2dce07-e7c8-4f61-b013-ea07ad224a5e

import Mathlib
import Definitions.hex_29.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SerreHolomorphicSectionsHolds
import Definitions.hex_a9.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompactSpacePts
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_8b.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SmoothSchemeDecomposeRelativeDimensionStatement
import Definitions.hex_0c.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HolomorphicLocalSectionsCompatibleStatement
import Definitions.hex_3c.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GagaSections
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Set
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Gaga
open Opposite
namespace GlobalTheory.CompanionTheory.Gaga
theorem _root_.solution {X Y : Scheme.{0}} (x : Sp ℂ ⟶ Y) (φ : Y ⟶ X) (U : X.Opens) (f : Γ(X, U)) :
    valAt' (x ≫ φ) U f = valAt' x (φ ⁻¹ᵁ U) ((φ.app U).hom f) := by
  unfold valAt'
  by_cases h : ⊤ ≤ x ⁻¹ᵁ (φ ⁻¹ᵁ U)
  · rw [dif_pos h, dif_pos (show ⊤ ≤ (x ≫ φ) ⁻¹ᵁ U from h)]
    unfold valAt
    congr 1
  · rw [dif_neg h, dif_neg (show ¬ ⊤ ≤ (x ≫ φ) ⁻¹ᵁ U from h)]
end GlobalTheory.CompanionTheory.Gaga

-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_GenFibNef_hilbFn_map_779233507c85
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:12:56.519159+00:00
-- url     : https://prove2.me/submissions/bea13948-69a6-4f3a-b5cc-e4ff86d9631a

import Mathlib
import Definitions.hex_95.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreExtra
import Definitions.hex_e1.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGenFibNef
import Theorems.hex_90.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_GenFibNef_finrank_gradedPiece_map_0f6591ed1a29
import Theorems.hex_91.hex_65.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_finrank_gradedPiece_map_d80caa80bd95


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver)
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing blockWeight IsMultiHomog IsMultiProjPrime gradedPiece hilbFn intNum
  genFib)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.GenFibNef
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {F₁ F₂ : Type} [Field F₁] [Field F₂] (e : F₁ ≃+* F₂)
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.GenFibNef
theorem _root_.solution (P : Ideal (MRing ι F₁)) :
    hilbFn (P.map (map (e : F₁ →+* F₂))) = hilbFn P := by
  funext m
  unfold hilbFn
  split_ifs
  · rw [finrank_gradedPiece_map]
  · rfl
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.GenFibNef

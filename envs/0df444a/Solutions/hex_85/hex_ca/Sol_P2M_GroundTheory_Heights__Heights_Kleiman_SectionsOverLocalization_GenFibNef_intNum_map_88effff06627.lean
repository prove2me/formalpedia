-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_GenFibNef_intNum_map_88effff06627
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:24:21.373638+00:00
-- url     : https://prove2.me/submissions/5897f23d-b209-4308-8cb4-d2f45897b517

import Mathlib
import Definitions.hex_95.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreExtra
import Definitions.hex_e1.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGenFibNef
import Theorems.hex_a8.hex_73.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_GenFibNef_hilbFn_map_779233507c85
import Theorems.hex_b6.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_hilbFn_map_ba3c10076c2a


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
theorem _root_.solution (P : Ideal (MRing ι F₁)) {n : ℕ} (bs : Fin n → K → ℤ) :
    intNum F₂ (P.map (map (e : F₁ →+* F₂))) bs = intNum F₁ P bs := by
  unfold intNum
  rw [hilbFn_map]
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.GenFibNef

-- Prove2me | solution 1 for GlobalTheory.ProjBlowup.pullForm_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:30:13.066832+00:00
-- url     : https://prove2.me/submissions/0f55d248-1407-4e53-9406-90269c5b5a96

import Mathlib
import Definitions.hex_25.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeneratesAlong
import Definitions.hex_db.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSectionsGenerateIdealProjective
import Theorems.hex_c8.hex_26.Thm_GlobalTheory_ProjSpace_formOn_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R GlobalTheory.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ProjBlowup
variable {R : Type} [CommRing R] {N : ℕ} {X : Scheme.{0}}
variable {φ : X ⟶ PSpace R N} {W V : X.Opens} {i j : Fin (N + 1)} {hi : W ≤ φ ⁻¹ᵁ chart R N i}
  {d : ℕ} {F : MvPolynomial (Fin (N + 1)) R}
namespace GlobalTheory.ProjBlowup
theorem _root_.solution : pullForm φ W i hi d 0 (isHomogeneous_zero _ R d) = 0 := by
  rw [pullForm, formOn_zero, map_zero]
end GlobalTheory.ProjBlowup

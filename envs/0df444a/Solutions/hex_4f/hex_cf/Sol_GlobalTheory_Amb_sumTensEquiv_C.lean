-- Prove2me | solution 1 for GlobalTheory.Amb.sumTensEquiv_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:55:11.48948+00:00
-- url     : https://prove2.me/submissions/c00be2bf-247a-4c7b-a6af-733ebb1551cc

import Mathlib
import Definitions.hex_9b.hex_10.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_PolyDef
import Definitions.hex_50.hex_3d.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_PolyPb
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped TensorProduct
open GlobalTheory GlobalTheory.Amb
variable {k : Type} [CommRing k]
namespace GlobalTheory.Amb
theorem _root_.solution (σ τ : Type) (r : k) :
    sumTensEquiv σ τ (MvPolynomial.C r) = algebraMap k (MvPolynomial σ k ⊗[k] MvPolynomial τ k) r := by
  have h1 : (MvPolynomial.sumAlgEquiv k τ σ) (MvPolynomial.C r) = MvPolynomial.C (MvPolynomial.C r) := by
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    rfl
  have h2 : (MvPolynomial.C (MvPolynomial.C r) : MvPolynomial τ (MvPolynomial σ k)) =
      MvPolynomial.monomial 0 (MvPolynomial.C r) := rfl
  show (MvPolynomial.algebraTensorAlgEquiv k (MvPolynomial σ k)).symm
    ((MvPolynomial.sumAlgEquiv k τ σ) (MvPolynomial.C r)) = _
  rw [h1, h2, MvPolynomial.algebraTensorAlgEquiv_symm_monomial, Algebra.TensorProduct.algebraMap_apply]
  rfl
end GlobalTheory.Amb

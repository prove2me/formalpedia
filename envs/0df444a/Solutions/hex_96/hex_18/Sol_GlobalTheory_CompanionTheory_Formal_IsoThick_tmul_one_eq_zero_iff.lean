-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Formal.IsoThick.tmul_one_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T07:59:26.234221+00:00
-- url     : https://prove2.me/submissions/34d65b6e-4f08-403e-aed9-452a86bdd457

import Mathlib
import Definitions.hex_6d.hex_1e.Def_PositivityTheory_PublishedTheorems_TowerLemmas_FormalTowerLemmas_Imports
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_55.hex_5f.Def_PositivityTheory_PublishedTheorems_UnitKilling_UnitAnnihilation_UnitAnnihilators_ExistsUnitKillsOfIdempotent
import Definitions.hex_5c.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsoOfThickenings

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out PositivityTheory.FormalThickening
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Formal GlobalTheory.CompanionTheory.Formal.IsoThick
open TensorProduct
namespace GlobalTheory.CompanionTheory.Formal.IsoThick
theorem _root_.solution {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (K : Ideal R)
    (m : M) : m ⊗ₜ[R] (1 : R ⧸ K) = 0 ↔ m ∈ (K • ⊤ : Submodule R M) := by
  have h : m ⊗ₜ[R] (1 : R ⧸ K) = 0 ↔ (TensorProduct.tensorQuotEquivQuotSMul M K).symm
      (Submodule.Quotient.mk m) = 0 := by rw [TensorProduct.tensorQuotEquivQuotSMul_symm_mk]
  rw [h, LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero]
end GlobalTheory.CompanionTheory.Formal.IsoThick

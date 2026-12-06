-- Prove2me | solution 1 for GlobalTheory.CurveRootGeometry.FrobFin.isIntegralHom_frob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:50:58.417476+00:00
-- url     : https://prove2.me/submissions/ec46bc5c-31e1-44a4-b7ec-052f942fe5d2

import Mathlib
import Definitions.hex_a4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntEmbCoe
import Definitions.hex_8d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusFiniteIdentityPoints
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CurveRootGeometry GlobalTheory.CurveRootGeometry.FrobFin
namespace GlobalTheory.CurveRootGeometry.FrobFin
theorem _root_.solution (q : ℕ) [Fact q.Prime] (C : Scheme.{0}) (h : (q : Γ(C, ⊤)) = 0) :
    IsIntegralHom (frob C q h) where
  isAffine_preimage U hU := hU
  isIntegral_app U hU := by
    intro x
    refine ⟨Polynomial.X ^ q - Polynomial.C (show Γ(C, U) from x),
      Polynomial.monic_X_pow_sub_C _ (Fact.out : q.Prime).ne_zero, ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero]
    exact (frob_app q h U x).symm
end GlobalTheory.CurveRootGeometry.FrobFin

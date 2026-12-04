-- Prove2me | solution 1 for GlobalTheory.ArInt.icls_zp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:30:03.851119+00:00
-- url     : https://prove2.me/submissions/e3ed9e1e-9683-4baa-8044-62ccb43fb9fc

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Theorems.hex_c8.hex_71.Thm_GlobalTheory_HermLB_icls_tens
import Theorems.hex_a6.hex_89.Thm_GlobalTheory_HermLB_icls_dual
import Theorems.hex_d4.hex_0d.Thm_GlobalTheory_HermLB_icls_pow
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArInt GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.CechPic GlobalTheory.Points GlobalTheory.ChartGlue
open GlobalTheory
variable {k : Type} [CommRing k] {X Y : Scheme.{0}} {p : X ⟶ Sp k} {q : Y ⟶ Sp k} {σ : k →+* ℂ}
open GlobalTheory.ArInt
open HermLB
variable {ι : Type} [Fintype ι]
namespace GlobalTheory.ArInt
theorem _root_.solution (L : HermLB p) (n : ℤ) : (zp L n).icls = n • L.icls := by
  rw [zp, icls_tens, icls_dual, icls_pow, icls_pow, ← natCast_zsmul, ← natCast_zsmul, ← sub_eq_add_neg,
    ← sub_smul, Int.toNat_sub_toNat_neg]
end GlobalTheory.ArInt

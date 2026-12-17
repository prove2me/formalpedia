-- Prove2me | solution 1 for GlobalTheory.LatChain.dg_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:14:26.87848+00:00
-- url     : https://prove2.me/submissions/24a2b342-6a12-4257-ad59-02631db1f6a5

import Mathlib
import Definitions.hex_aa.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriModOfBlockTriangular
import Definitions.hex_b1.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularFrameDiagonalRatiosStatement
import Definitions.hex_32.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularModulusProductsStatement
import Definitions.hex_25.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTransitionMatrixOfGenerators
import Theorems.hex_4c.hex_d5.Thm_GlobalTheory_LatChain_dg_inv_mul_dg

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
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx GlobalTheory.ConstLat GlobalTheory.LatChain Filter Topology
open scoped Classical
open GlobalTheory GlobalTheory.LatChain
variable {K : Type} [Field K] {N : ℕ}
namespace GlobalTheory.LatChain
theorem _root_.solution (j : Fin N) {γ : K} (hγ : γ ≠ 0) : (dg j γ)⁻¹ = dg j γ⁻¹ :=
  Matrix.inv_eq_left_inv (dg_inv_mul_dg j hγ)
end GlobalTheory.LatChain

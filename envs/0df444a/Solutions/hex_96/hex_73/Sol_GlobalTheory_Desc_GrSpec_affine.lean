-- Prove2me | solution 1 for GlobalTheory.Desc.GrSpec.affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:21:43.483512+00:00
-- url     : https://prove2.me/submissions/8e87885f-5385-49e1-b1eb-0d64e45faa9d

import Definitions.hex_d1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiAlgebraMap
import Definitions.hex_ec.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralSeparatedProjModelGradedFunctions
import Theorems.hex_f3.hex_db.Thm_GlobalTheory_Desc_GrSpec_Dp_of_mem
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
noncomputable section
open GlobalTheory GlobalTheory.Desc GlobalTheory.Desc.GrSpec
open Polynomial HomogeneousLocalization
variable {R F : Type} [CommRing R] [Field F] {c₀ : R →+* F} {N : ℕ → Set F} (hN : GradedFam c₀ N)
namespace GlobalTheory.Desc.GrSpec
theorem _root_.solution {k : ℕ} (hk : 1 ≤ k) {b : F} (hb : b ∈ N k) : IsAffineOpen (Dp hN k b) := by
  rw [Dp_of_mem hN hb]
  exact Proj.isAffineOpen_basicOpen _ _ (hel_mem hN k b hb) (by omega)
end GlobalTheory.Desc.GrSpec

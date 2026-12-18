-- Prove2me | solution 1 for GlobalTheory.OpenOmega.comp_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T23:37:00.459113+00:00
-- url     : https://prove2.me/submissions/4d0fe70b-7e3f-4ebf-b13a-6af0580e0dbb

import Mathlib
import Definitions.hex_a4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpOverFstComp
import Definitions.hex_37.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiSqZeroNaturality
import Definitions.hex_58.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiNaturalityModule
import Definitions.hex_19.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecPropertyOfTorsionBijective
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_2b.hex_1b.Thm_GlobalTheory_FrameMove_comp_pow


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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
open GlobalTheory.SqZeroPt
open scoped GlobalTheory.SqZeroPt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.OpenOmega
open GlobalTheory GlobalTheory.OpenOmega
namespace GlobalTheory.OpenOmega
theorem _root_.solution {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] {X Y : Over (Sp R)} (f : X ⟶ Y)
    (z : Y ⟶ G) {N : ℕ} (h : z ^ N = 1) : (f ≫ z) ^ N = 1 := by
  rw [← MonObj.comp_pow, h, MonObj.comp_one]
end GlobalTheory.OpenOmega

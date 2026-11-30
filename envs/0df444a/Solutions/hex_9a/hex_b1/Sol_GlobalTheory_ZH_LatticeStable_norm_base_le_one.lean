-- Prove2me | solution 1 for GlobalTheory.ZH.LatticeStable.norm_base_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:57:48.764466+00:00
-- url     : https://prove2.me/submissions/70a53800-244c-47e7-8b06-94fa88a1031e

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_9b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AddHomExtSingle
import Definitions.hex_28.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisLatticeNear
import Definitions.hex_cc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemSpanRowsIffCoordsMem
import Definitions.hex_72.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisTestLattice
import Definitions.hex_dc.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EEContainsStableWeightZero
import Theorems.hex_5b.hex_70.Thm_GlobalTheory_ZH_RatModel_Cen_norm_val_le_one
import Theorems.hex_ef.hex_b5.Thm_GlobalTheory_ZH_RatModel_norm_val_le_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.LatticeStable
open FreeNear TestBasis
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω}
variable {p : ℕ} [Fact p.Prime] {y₀ : S.R →+* PadicAlgCl p} (τ : S.Test p y₀)
variable {M : RatModel o Ω} {U₀ : M.Z.Opens}
namespace GlobalTheory.ZH.LatticeStable
theorem _root_.solution {U₁ : Set M.Z} {z : M.Z} {y : Sp (OO p) ⟶ M.Z} (hc : M.Cen U₁ z y) (hat : S.At M y y₀)
    (a : o) : ‖y₀ (algebraMap o S.R a)‖ ≤ 1 := by
  rw [hat]
  exact hc.norm_val_le_one (Subalgebra.algebraMap_mem _ a)
end GlobalTheory.ZH.LatticeStable

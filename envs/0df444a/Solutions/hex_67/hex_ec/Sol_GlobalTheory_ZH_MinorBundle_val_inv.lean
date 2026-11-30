-- Prove2me | solution 1 for GlobalTheory.ZH.MinorBundle.val_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:37:43.770233+00:00
-- url     : https://prove2.me/submissions/3a6ca34e-0b89-449a-b379-08112f396541

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanEqSpanMinor
import Definitions.hex_72.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisTestLattice
import Definitions.hex_fa.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBundleOfDividingMaximalMinor
import Theorems.hex_73.hex_07.Thm_GlobalTheory_ZH_MinorBundle_exists_inv
import Theorems.hex_60.hex_43.Thm_GlobalTheory_ZH_MinorBundle_det_mem
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_ZH_MinorBundle_val_det
import Theorems.hex_3e.hex_9d.Thm_GlobalTheory_ZH_RatModel_val_ne_zero_iff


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
open Matrix GlobalTheory.ZH.DualLattice
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.MinorBundle
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω} {J : Type} [Fintype J] [DecidableEq J]
  {K : Type} [Field K] {y : Sp K ⟶ M.Z} {ξ : M.Z}
namespace GlobalTheory.ZH.MinorBundle
theorem _root_.solution (h : Set.range y = {ξ}) {B : Matrix J J Ω} (hB : ∀ i j, B i j ∈ M.O ξ)
    (h0 : (B.map (M.val y)).det ≠ 0) :
    (∀ i j, B⁻¹ i j ∈ M.O ξ) ∧ B⁻¹.map (M.val y) = (B.map (M.val y))⁻¹ := by
  rw [← val_det (RatModel.specializes_of_range_eq h) hB] at h0
  have hu := (RatModel.isUnit_O_iff _).1 ((RatModel.val_ne_zero_iff h ⟨_, det_mem _ hB⟩).1 h0)
  obtain ⟨C, hC, e⟩ := exists_inv (M.O ξ) hB hu.1 hu.2
  refine ⟨fun i j => e ▸ (C i j).2, (Matrix.inv_eq_right_inv ?_).symm⟩
  have := congrArg (RatModel.valHom y ξ h).mapMatrix hC
  rw [map_mul, map_one] at this
  rw [e]
  exact this
end GlobalTheory.ZH.MinorBundle

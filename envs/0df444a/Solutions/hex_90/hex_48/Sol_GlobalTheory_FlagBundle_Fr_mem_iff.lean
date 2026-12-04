-- Prove2me | solution 1 for GlobalTheory.FlagBundle.Fr.mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:30:12.697663+00:00
-- url     : https://prove2.me/submissions/56597370-d76f-423c-ae31-af92db3ce47c

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
import Theorems.hex_aa.hex_1f.Thm_GlobalTheory_FlagBundle_Mat_inv_mul
import Theorems.hex_86.hex_e9.Thm_GlobalTheory_FlagBundle_Mat_mul_inv_rev
import Theorems.hex_49.hex_81.Thm_GlobalTheory_FlagBundle_Par_mul
import Theorems.hex_41.hex_ed.Thm_GlobalTheory_FlagBundle_Fr_det_ne
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_Chow_IsBlockHomogeneous_mul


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
open GlobalTheory GlobalTheory.FlagBundle
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier
variable {ι : Type} {m : ι → ℕ}
variable {F : Type} [Field F] {Ω Ω' : Type} [Field Ω] [Algebra F Ω] [Field Ω'] [Algebra F Ω']
open GlobalTheory.FlagBundle.Fr
variable {M : RatModel F Ω} {k : ι → ℕ}
variable (S : Fr M m k)
variable {S} {z : M.Z} {A A' : Mat m Ω}
namespace GlobalTheory.FlagBundle.Fr
theorem _root_.solution (h : A ∈ S.S z) : A' ∈ S.S z ↔ Par k (M.O z).toSubring (A' * A⁻¹) := by
  obtain ⟨U, B, hz, hB, hU⟩ := S.loc z
  have h1 := (hU z hz A).1 h
  rw [hU z hz A']
  constructor
  · intro h2
    have := h2.mul h1.inv
    rwa [Mat.mul_inv_rev, Mat.inv_inv hB, ← mul_assoc, mul_assoc A', Mat.inv_mul hB, mul_one] at this
  · intro h2
    have := h2.mul h1
    rwa [← mul_assoc, mul_assoc A', Mat.inv_mul (det_ne h), mul_one] at this
end GlobalTheory.FlagBundle.Fr

-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.card_lubinTateTorsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:19:05.290266+00:00
-- url     : https://prove2.me/submissions/b7bfe431-481e-4c50-9b25-3a618974df23

import Mathlib
import Definitions.hex_f6.hex_70.Def_GroundTheory_LocalFields_LubinTatePoints
import Definitions.hex_50.hex_55.Def_GroundTheory_LocalFields_Eisenstein
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
import Theorems.hex_be.hex_1c.Thm_GroundTheory_LocalField_FormalGroup_card_lubinTateTorsion_ltPoly
import Theorems.hex_d6.hex_5a.Thm_GroundTheory_LocalField_FormalGroup_lubinTatePointEquiv_mem_torsion_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Polynomial
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
variable {π : 𝒪[K]} {hπ : Irreducible π}
variable [IsSepClosed Ω]
variable {f : PowerSeries 𝒪[K]}
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution (hf : IsLubinTateSeries π f) (n : ℕ) :
    Nat.card (lubinTateTorsion Ω (hπ := hπ) hf n) = Nat.card 𝓀[K] ^ n := by
  rw [← card_lubinTateTorsion_ltPoly (Ω := Ω) (hπ := hπ) n]
  exact Nat.card_congr ((lubinTatePointEquiv hf (isLubinTateSeries_ltPoly π)).toEquiv.subtypeEquiv
    fun x => (lubinTatePointEquiv_mem_torsion_iff hf _ n x).symm).symm
end GroundTheory.LocalField.FormalGroup

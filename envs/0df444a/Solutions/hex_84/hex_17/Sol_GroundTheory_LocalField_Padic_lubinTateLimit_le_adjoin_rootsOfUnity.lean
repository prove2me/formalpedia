-- Prove2me | solution 1 for GroundTheory.LocalField.Padic.lubinTateLimit_le_adjoin_rootsOfUnity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:36:40.060554+00:00
-- url     : https://prove2.me/submissions/c273accb-1a4b-4a4e-9598-ec580765a515

import Mathlib
import Definitions.hex_7c.hex_51.Def_GroundTheory_LocalFields_Existence
import Definitions.hex_10.hex_ae.Def_GroundTheory_LocalFields_LubinTateLimit
import Definitions.hex_b9.hex_4f.Def_GroundTheory_LocalFields_PrincipalUnitsRank
import Definitions.hex_56.hex_2b.Def_GroundTheory_LocalFields_MaximalAbelianExtension
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Theorems.hex_80.hex_da.Thm_GroundTheory_LocalField_Padic_lubinTateField_le_adjoin_rootsOfUnity
import Theorems.hex_08.hex_c3.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_mono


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
open IntermediateField ValuativeRel
open GroundTheory GroundTheory.LocalField
open Abstract GroundTheory.LocalField.FormalGroup
open GroundTheory.LocalField.Padic
open Polynomial
variable (p : ℕ) [hp : Fact p.Prime]
variable {Ω : Type*} [Field Ω] [Algebra ℚ_[p] Ω] [IsSepClosed Ω] [Algebra.IsSeparable ℚ_[p] Ω]
namespace GroundTheory.LocalField.Padic
theorem _root_.solution [ValuativeRel Ω] [TopologicalSpace Ω]
    [IsValuativeTopology Ω] [ValuativeExtension ℚ_[p] Ω] :
    lubinTateLimit Ω (irreducible_natCast_integer p) ≤
      adjoin ℚ_[p] {ζ : Ω | ∃ n : ℕ, ζ ^ (p ^ n) = 1} := by
  rw [lubinTateLimit_eq _ (isLubinTateSeries_multiplicativeLTPoly p)]
  exact iSup_le fun n => (lubinTateField_le_adjoin_rootsOfUnity p n).trans
    (adjoin.mono _ _ _ fun ζ (hζ : ζ ^ (p ^ n) = 1) =>
      show ∃ n : ℕ, ζ ^ (p ^ n) = 1 from ⟨n, hζ⟩)
end GroundTheory.LocalField.Padic

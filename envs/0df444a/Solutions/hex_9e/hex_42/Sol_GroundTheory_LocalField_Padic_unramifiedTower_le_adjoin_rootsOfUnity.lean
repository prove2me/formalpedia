-- Prove2me | solution 1 for GroundTheory.LocalField.Padic.unramifiedTower_le_adjoin_rootsOfUnity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:18:27.704658+00:00
-- url     : https://prove2.me/submissions/b91afd67-50c3-4403-8722-32444b899698

import Mathlib
import Definitions.hex_7c.hex_51.Def_GroundTheory_LocalFields_Existence
import Definitions.hex_10.hex_ae.Def_GroundTheory_LocalFields_LubinTateLimit
import Definitions.hex_b9.hex_4f.Def_GroundTheory_LocalFields_PrincipalUnitsRank
import Definitions.hex_56.hex_2b.Def_GroundTheory_LocalFields_MaximalAbelianExtension
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber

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
omit [Algebra.IsSeparable ℚ_[p] Ω]
namespace GroundTheory.LocalField.Padic
theorem _root_.solution (m : ℕ) :
    unramifiedTower ℚ_[p] Ω m ≤
      adjoin ℚ_[p] {ζ : Ω | ζ ^ (p ^ (m + 1).factorial - 1) = 1} := by
  rw [unramifiedTower, adjoin_simple_le_iff]
  refine subset_adjoin _ _ ?_
  have h := (isPrimitiveRoot_unramifiedTowerRoot (K := ℚ_[p]) (Ω := Ω) m).pow_eq_one
  rwa [card_residueField] at h
end GroundTheory.LocalField.Padic

-- Prove2me | solution 1 for GroundTheory.LocalField.Padic.coprime_pow_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:12:24.967976+00:00
-- url     : https://prove2.me/submissions/f9056b84-8ae0-4f7d-8e7a-c5d5c31a47fe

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
namespace GroundTheory.LocalField.Padic
theorem _root_.solution {k : ℕ} (hk : k ≠ 0) : (p ^ k - 1).Coprime p := by
  rw [Nat.coprime_comm, hp.out.coprime_iff_not_dvd]
  intro h
  have h1 : p ∣ p ^ k := dvd_pow_self p hk
  have h2 := Nat.dvd_sub h1 h
  rw [Nat.sub_sub_self (Nat.one_le_pow _ _ hp.out.pos)] at h2
  exact hp.out.one_lt.ne' (Nat.dvd_one.1 h2)
end GroundTheory.LocalField.Padic

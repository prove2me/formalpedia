-- Prove2me | solution 1 for GroundTheory.LocalField.Padic.val_smul_of_mem_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:22:03.297551+00:00
-- url     : https://prove2.me/submissions/bbb61ae8-53d5-49b0-bf5c-ecfabcb950ca

import Mathlib
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
import Definitions.hex_8d.hex_5a.Def_GroundTheory_LocalFields_ExplicitQp
import Theorems.hex_e9.hex_2c.Thm_GroundTheory_LocalField_Padic_val_natCast_smul
import Theorems.hex_5f.hex_c3.Thm_GroundTheory_LocalField_FormalGroup_mem_lubinTateTorsion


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
variable (p : ℕ) [hp : Fact p.Prime]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra ℚ_[p] Ω] [ValuativeExtension ℚ_[p] Ω] [Algebra.IsAlgebraic ℚ_[p] Ω]
namespace GroundTheory.LocalField.Padic
theorem _root_.solution {n : ℕ}
    {x : IdealPoint Ω (lubinTateFormalGroup (irreducible_natCast_integer p)
      (isLubinTateSeries_multiplicativeLTPoly p))}
    (hx : x ∈ lubinTateTorsion Ω (isLubinTateSeries_multiplicativeLTPoly p) n) {a : 𝒪[ℚ_[p]]} {k : ℕ}
    (hak : (p : 𝒪[ℚ_[p]]) ^ n ∣ a - k) :
    (a • x).val = (1 + x.val) ^ k - 1 := by
  obtain ⟨c, hc⟩ := hak
  have h0 : ((p : 𝒪[ℚ_[p]]) ^ n) • x = 0 := (mem_lubinTateTorsion _ n x).1 hx
  have : a • x = (k : 𝒪[ℚ_[p]]) • x := by
    rw [← sub_eq_zero, ← sub_smul, hc, mul_comm, mul_smul, h0, smul_zero]
  rw [this, val_natCast_smul]
end GroundTheory.LocalField.Padic

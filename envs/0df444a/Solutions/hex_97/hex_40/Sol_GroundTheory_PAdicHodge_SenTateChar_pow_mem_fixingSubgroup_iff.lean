-- Prove2me | solution 1 for GroundTheory.PAdicHodge.SenTateChar.pow_mem_fixingSubgroup_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:31:29.359701+00:00
-- url     : https://prove2.me/submissions/3272102d-057e-41ae-a049-c5cea808415c

import Mathlib
import Definitions.hex_72.hex_f2.Def_GroundTheory_PAdicHodge_FieldOfNormsCyclBase
import Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
import Definitions.hex_f3.hex_27.Def_GroundTheory_PAdicHodge_NormalizedTrace
import Definitions.hex_6c.hex_f8.Def_GroundTheory_PAdicHodge_SenTateCharStep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.SenTateChar
open CyclNorms GroundTheory.LocalField ValuativeRel Polynomial Module
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
  [FiniteDimensional ℚ_[p] K]
variable (M M' : IntermediateField K (PadicAlgCl p)) (hMM' : M ≤ M') [FiniteDimensional K M']
  {τ : Gal(PadicAlgCl p/K)} (hτM : τ ∈ M.fixingSubgroup)
  (hτp : τ ^ p ∈ M'.fixingSubgroup) (hτ1 : τ ∉ M'.fixingSubgroup)
  (hgen : ∀ σ ∈ M.fixingSubgroup, ∃ j : ℕ, ∀ y ∈ M', σ y = (τ ^ j) y)
omit [FiniteDimensional ℚ_[p] K] [FiniteDimensional K M']
include hτp hτ1
namespace GroundTheory.PAdicHodge.SenTateChar
theorem _root_.solution (m : ℕ) : τ ^ m ∈ M'.fixingSubgroup ↔ p ∣ m := by
  constructor
  · intro hm
    by_contra hdvd
    have hcop : Nat.Coprime m p := (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hdvd))
    have hg := Nat.gcd_eq_gcd_ab m p
    rw [hcop.gcd_eq_one, Nat.cast_one] at hg
    have : τ = (τ ^ m) ^ (Nat.gcdA m p) * (τ ^ p) ^ (Nat.gcdB m p) := by
      rw [← zpow_natCast, ← zpow_natCast τ p, ← zpow_mul, ← zpow_mul, ← zpow_add, ← hg, zpow_one]
    exact hτ1 (this ▸ mul_mem (zpow_mem hm _) (zpow_mem hτp _))
  · rintro ⟨c, rfl⟩
    rw [pow_mul]
    exact pow_mem hτp c
end GroundTheory.PAdicHodge.SenTateChar

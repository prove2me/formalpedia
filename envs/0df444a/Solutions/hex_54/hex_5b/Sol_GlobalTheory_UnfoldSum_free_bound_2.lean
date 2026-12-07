-- Prove2me | solution 2 for GlobalTheory.UnfoldSum.free_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:19:08.203988+00:00
-- url     : https://prove2.me/submissions/0958db2d-3460-4cce-bb3b-8eafbac7d8a0

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_91.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizerStatement
import Definitions.hex_e5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralPeriodicCompactSupportEqFiniteSumStatement
import Definitions.hex_e8.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingIntegralEqFiniteSumOverNumberField
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_UnfoldSum_wt_ne_zero
import Theorems.hex_ae.hex_45.Thm_GlobalTheory_UnfoldSum_coords_apply
import Theorems.hex_24.hex_e2.Thm_GlobalTheory_UnfoldSum_free_wt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
open GlobalTheory GlobalTheory.UnfoldSum
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {U U' : Type} [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U'] {c : ℕ}
namespace GlobalTheory.UnfoldSum
theorem _root_.solution (ϖ : kˣ) (hv : valuation k (ϖ : k) < 1) {A : ℕ} (hA : c + 1 ≤ A)
    {x : Matrix (U ⊕ Fin c) (U' ⊕ Fin (c + 1)) k}
    (hx : IntM ((typeFrame ϖ (Equiv.refl (U ⊕ Fin c))).coords (typeFrame ϖ (Equiv.refl (U' ⊕ Fin (c + 1)))) x))
    (rs : (U ⊕ Fin c) × (U' ⊕ Fin (c + 1))) (h : Free 1 rs) :
    valuation k (x rs.1 rs.2) ≤ valuation k (((ϖ ^ A)⁻¹ : kˣ) : k) := by
  obtain ⟨m, hm, hw⟩ := free_wt ϖ rs h
  have hI := hx rs.1 rs.2
  rw [coords_apply, hw] at hI
  have e1 : (wt ϖ rs.1)⁻¹ * x rs.1 rs.2 * (wt ϖ rs.1 * (ϖ : k) ^ m * ϖ) = x rs.1 rs.2 * (ϖ : k) ^ (m + 1) := by
    have := wt_ne_zero ϖ rs.1
    field_simp
    ring
  rw [e1, Valuation.mem_integer_iff] at hI
  have e2 : x rs.1 rs.2 = x rs.1 rs.2 * (ϖ : k) ^ (m + 1) * (ϖ : k) ^ (A - (m + 1)) * (((ϖ ^ A)⁻¹ : kˣ) : k) := by
    rw [mul_assoc (x rs.1 rs.2), ← pow_add, Nat.add_sub_cancel' (by omega), Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ϖ.ne_zero), mul_one]
  rw [e2, map_mul, map_mul, map_pow]
  refine mul_le_of_le_one_left zero_le' (mul_le_one' hI (pow_le_one' hv.le _))
end GlobalTheory.UnfoldSum

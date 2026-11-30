-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.fock_ratio_det_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:03:16.716312+00:00
-- url     : https://prove2.me/submissions/3fe94310-e919-4043-9922-2e9297934d7e

import Definitions.hex_83.hex_b8.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ColAddGenCastSuccRename
import Definitions.hex_0a.hex_cf.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_XiNorm
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_23.hex_5e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_InitMinorIdEqLpMinor
import Theorems.hex_78.hex_79.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_hw_add_const
import Theorems.hex_d3.hex_47.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_detConst_pos
import Theorems.hex_8c.hex_d1.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_xnN_det_pow_mul
import Theorems.hex_95.hex_8f.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_fockF_self_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution {m : ℕ} (ν : Fin (m + 1) → ℕ) (hν : Antitone ν) (c : ℕ) (f : MvPolynomial (Fin (m + 1) × Fin (m + 1)) ℂ)
    (hf : f ∈ weyl ℂ (m + 1) (m + 1) le_rfl ν) :
    Formalism.REAL.fockF (lpMinor ℂ (r := m + 1) (n := m + 1) (m + 1) le_rfl le_rfl ^ c * f)
              (lpMinor ℂ (r := m + 1) (n := m + 1) (m + 1) le_rfl le_rfl ^ c * f) /
      Formalism.REAL.fockF (hw ℂ le_rfl (fun s => ν s + c)) (hw ℂ le_rfl (fun s => ν s + c)) =
    Formalism.REAL.fockF f f / Formalism.REAL.fockF (hw ℂ le_rfl ν) (hw ℂ le_rfl ν) := by
  have hhw : hw ℂ le_rfl ν ∈ weyl ℂ (m + 1) (m + 1) le_rfl ν := Submodule.subset_span ⟨[], rfl⟩
  rw [hw_add_const, mul_comm (hw ℂ le_rfl ν), fockF_self_eq, fockF_self_eq, fockF_self_eq, fockF_self_eq,
    xnN_det_pow_mul ν hν c f hf, xnN_det_pow_mul ν hν c _ hhw, ← Complex.ofReal_div, ← Complex.ofReal_div,
    mul_div_mul_left _ _ (detConst_pos ν c).ne']
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality

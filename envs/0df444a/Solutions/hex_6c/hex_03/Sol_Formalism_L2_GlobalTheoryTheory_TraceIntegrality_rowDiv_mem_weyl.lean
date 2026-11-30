-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.rowDiv_mem_weyl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:00:43.303125+00:00
-- url     : https://prove2.me/submissions/b80b106f-88e5-4e6a-a0a7-8ae58e898c36

import Definitions.hex_83.hex_b8.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ColAddGenCastSuccRename
import Definitions.hex_0a.hex_cf.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_XiNorm
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_23.hex_5e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_InitMinorIdEqLpMinor
import Theorems.hex_b5.hex_18.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_rowDiv_add
import Theorems.hex_39.hex_57.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_rowDiv_smul
import Theorems.hex_ed.hex_0d.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_rowDiv_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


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
theorem _root_.solution (R : Type) [CommRing R] {r n : ℕ} (hn : n ≤ r) (ν : Fin n → ℕ) (a b : Fin r) (k : ℕ)
    (f : MvPolynomial (Fin r × Fin n) R) (hf : f ∈ weyl R r n hn ν) : rowDiv R a b k f ∈ weyl R r n hn ν := by
  unfold weyl at hf ⊢
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    exact Submodule.subset_span ⟨(a, b, k) :: w, rfl⟩
  | zero => rw [rowDiv_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [rowDiv_add]; exact Submodule.add_mem _ hx hy
  | smul t x _ hx => rw [rowDiv_smul]; exact Submodule.smul_mem _ t hx
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality

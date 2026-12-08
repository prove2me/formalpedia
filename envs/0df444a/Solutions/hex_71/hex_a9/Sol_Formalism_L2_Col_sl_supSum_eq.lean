-- Prove2me | solution 1 for Formalism.L2.Col.sl_supSum_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T03:57:50.331089+00:00
-- url     : https://prove2.me/submissions/37bba939-ee7e-448d-aaea-fb49b8d0d129

import Mathlib
import Definitions.hex_d0.hex_25.Def_Formalism_LocalToGlobal_Columns_OcbLevIsSym
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
import Definitions.hex_c9.hex_43.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_SymLevEnt
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {κ K : Type} [CommRing κ] [Field K]
namespace Formalism.L2.Col
theorem _root_.solution {n a : ℕ} (S : Finset ℕ) (A : Matrix (Fin n) (Fin n) κ) :
    supSum a S A = ∑ i ∈ Finset.range n,
      if i + 1 < a ∧ i ∈ S then (if h : i + 1 < n then A ⟨i, by omega⟩ ⟨i + 1, h⟩ else 0) else 0 := by
  unfold supSum
  rw [← Fin.sum_univ_eq_sum_range (fun i => if i + 1 < a ∧ i ∈ S then (if h : i + 1 < n then A ⟨i, by omega⟩ ⟨i + 1, h⟩ else 0)
    else 0) n]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hc : i.val + 1 < a ∧ i.val ∈ S
  · rw [if_pos hc]
    by_cases hi1 : i.val + 1 < n
    · rw [dif_pos hi1, Finset.sum_eq_single ⟨i.val + 1, hi1⟩]
      · rw [if_pos ⟨rfl, hc.1, hc.2⟩]
      · intro b _ hb
        rw [if_neg]
        rintro ⟨h1, -, -⟩
        exact hb (Fin.ext h1.symm)
      · intro hh
        exact absurd (Finset.mem_univ _) hh
    · rw [dif_neg hi1]
      apply Finset.sum_eq_zero
      intro b _
      rw [if_neg]
      rintro ⟨h1, -, -⟩
      have := b.2
      omega
  · rw [if_neg hc]
    apply Finset.sum_eq_zero
    intro b _
    rw [if_neg]
    rintro ⟨h1, h2, h3⟩
    exact hc ⟨by omega, h3⟩
end Formalism.L2.Col

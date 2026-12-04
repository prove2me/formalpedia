-- Prove2me | solution 1 for Formalism.L2.Col.clS_chArg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:45:21.925562+00:00
-- url     : https://prove2.me/submissions/b1024f0a-a2ae-4e2a-9128-423c5eea46a6

import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_1f.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnfoldingEquivalence_CompSymmComp
import Definitions.hex_15.hex_c8.Def_Formalism_LocalToGlobal_Columns_FreePointColumnFormula
import Theorems.hex_5c.hex_6e.Thm_Formalism_L2_Col_clS_single_eN
import Theorems.hex_92.hex_42.Thm_Formalism_L2_Col_clS_entry
import Theorems.hex_d7.hex_b7.Thm_Formalism_L2_Col_free_point_later_column
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fe.hex_f2.Thm_Formalism_L2_Th1_A_CubeR_mem_range
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n' n c : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {r : Sp E (n' + (c + 1)) ≃ₗ[E] Sp E (n' + (c + 1))} (hr : Loc.R1cond E n' (c + 1) r) (y : HomE E n' n)
    (t : Loc.FC n' (c + 1) n c → E) :
    Loc.chArg (n' := n') (c' := c + 1) (n := n) (c := c) (Loc.xx1 y t ∘ₗ r.toLinearMap) =
      Loc.chArg (n' := n') (c' := c + 1) (n := n) (c := c) (Loc.xx1 y t) + Loc.n1Arg r := by
  unfold Loc.chArg Loc.n1Arg
  rw [Nat.add_sub_cancel, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < c := Finset.mem_range.1 hi
  have hs : n' + i + 1 < n' + (c + 1) := by omega
  have hs0 : n' + i < n' + (c + 1) := by omega
  have hl : n + i < n + c := by omega
  have e1 : Loc.eN E (n' + (c + 1)) (n' + i + 1) = Pi.single (⟨n' + i + 1, hs⟩ : Fin (n' + (c + 1))) 1 :=
    (clS_single_eN (E := E) (⟨n' + i + 1, hs⟩ : Fin (n' + (c + 1)))).symm
  unfold Loc.atN
  rw [dif_pos hl, dif_pos hl, dif_pos hs0, e1, clS_entry _ hr ⟨n' + i + 1, hs⟩ (by show n' ≤ n' + i + 1; omega) ⟨n + i, hl⟩]
  congr 1
  have e2 : ∀ s' : Fin (n' + (c + 1)), (if s'.1 < (⟨n' + i + 1, hs⟩ : Fin (n' + (c + 1))).1 then
      r (Pi.single ⟨n' + i + 1, hs⟩ 1) s' * Loc.xx1 y t (Pi.single s' 1) ⟨n + i, hl⟩ else 0) =
      if s' = ⟨n' + i, hs0⟩ then r (Pi.single ⟨n' + i + 1, hs⟩ 1) ⟨n' + i, hs0⟩ else 0 := by
    intro s'
    by_cases h1 : s'.1 < n' + i + 1
    · rw [if_pos h1, free_point_later_column y t ⟨n + i, hl⟩ s' (by show n ≤ n + i; omega) (by show s'.1 ≤ n' + (n + i - n); omega)]
      by_cases h2 : s' = ⟨n' + i, hs0⟩
      · rw [if_pos h2, if_pos (by rw [h2]; show n' + i = n' + (n + i - n); omega), mul_one, h2]
      · rw [if_neg h2, if_neg (fun h3 => h2 (Fin.ext (by show s'.1 = n' + i; have : s'.1 = n' + (n + i - n) := h3; omega))), mul_zero]
    · rw [if_neg h1, if_neg (fun h2 => h1 (by rw [h2]; show n' + i < n' + i + 1; omega))]
  rw [Finset.sum_congr rfl fun s' _ => e2 s', Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]
end Formalism.L2.Col

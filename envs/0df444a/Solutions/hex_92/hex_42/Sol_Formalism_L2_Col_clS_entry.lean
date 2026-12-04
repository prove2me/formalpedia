-- Prove2me | solution 1 for Formalism.L2.Col.clS_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:14:24.194124+00:00
-- url     : https://prove2.me/submissions/de2f94bb-048d-4c92-9b6c-b45c538c264f

import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_1f.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnfoldingEquivalence_CompSymmComp
import Definitions.hex_15.hex_c8.Def_Formalism_LocalToGlobal_Columns_FreePointColumnFormula
import Theorems.hex_25.hex_85.Thm_Formalism_L2_Col_clS_apply_sum
import Theorems.hex_e5.hex_b5.Thm_Formalism_L2_Col_clS_rho_hi
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs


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
theorem _root_.solution (x : HomE E (n' + (c + 1)) (n + c)) {r : Sp E (n' + (c + 1)) ≃ₗ[E] Sp E (n' + (c + 1))}
    (hr : Loc.R1cond E n' (c + 1) r) (s : Fin (n' + (c + 1))) (hs : n' ≤ s.1) (l : Fin (n + c)) :
    (x ∘ₗ r.toLinearMap) (Pi.single s 1) l =
      x (Pi.single s 1) l + ∑ s' : Fin (n' + (c + 1)), if s'.1 < s.1 then r (Pi.single s 1) s' * x (Pi.single s' 1) l else 0 := by
  show x (r (Pi.single s 1)) l = _
  rw [clS_apply_sum x]
  have e : ∀ s' : Fin (n' + (c + 1)), r (Pi.single s 1) s' * x (Pi.single s' 1) l =
      (if s' = s then x (Pi.single s 1) l else 0) + if s'.1 < s.1 then r (Pi.single s 1) s' * x (Pi.single s' 1) l else 0 := by
    intro s'
    by_cases h : s'.1 < s.1
    · rw [if_pos h, if_neg (fun h' => by rw [h'] at h; exact lt_irrefl _ h), zero_add]
    · rw [if_neg h, add_zero, clS_rho_hi hr s s' hs (by omega)]
      by_cases h2 : s' = s
      · rw [if_pos h2, if_pos h2, one_mul, h2]
      · rw [if_neg h2, if_neg h2, zero_mul]
  rw [Finset.sum_congr rfl fun s' _ => e s', Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ s, if_pos (Finset.mem_univ _)]
end Formalism.L2.Col

-- Prove2me | solution 1 for GlobalTheory.LocalData.norm_natCast_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:32:13.855695+00:00
-- url     : https://prove2.me/submissions/6b5cd305-9a68-4868-8c27-98a58e912b1a

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.S.Loc NumberField IsDedekindDomain ValuativeRel Topology Filter
open scoped TensorProduct
open GlobalTheory GlobalTheory.LocalData
variable {K : Type*} [NormedField K] [IsUltrametricDist K] (l : ℕ) [hl : Fact l.Prime]
namespace GlobalTheory.LocalData
theorem _root_.solution (h : ‖(l : K)‖ < 1) {m : ℕ} (hm : ¬ l ∣ m) : ‖(m : K)‖ = 1 := by
  by_contra hne
  have hm1 : ‖(m : K)‖ < 1 := lt_of_le_of_ne (IsUltrametricDist.norm_natCast_le_one K m) hne
  have hc : IsCoprime (l : ℤ) (m : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hl.out).2 hm)
  obtain ⟨s, t, hst⟩ := hc
  have h1 : (s : K) * l + t * m = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → K) hst
  have := IsUltrametricDist.norm_add_le_max ((s : K) * l) (t * m)
  rw [h1, norm_one, norm_mul, norm_mul] at this
  refine absurd this (not_le.2 (max_lt ?_ ?_))
  · exact mul_lt_one_of_nonneg_of_lt_one_right (IsUltrametricDist.norm_intCast_le_one K s)
      (norm_nonneg _) h
  · exact mul_lt_one_of_nonneg_of_lt_one_right (IsUltrametricDist.norm_intCast_le_one K t)
      (norm_nonneg _) hm1
end GlobalTheory.LocalData

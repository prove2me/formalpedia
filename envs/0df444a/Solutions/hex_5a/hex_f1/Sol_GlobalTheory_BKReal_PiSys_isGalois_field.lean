-- Prove2me | solution 1 for GlobalTheory.BKReal.PiSys.isGalois_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:14:04.760263+00:00
-- url     : https://prove2.me/submissions/93d17f3b-3a7a-4c20-8299-ad33614a74d3

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_26.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RealisesUnitPow
import Definitions.hex_55.hex_90.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CrisToODToOCr
import Definitions.hex_cc.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIterateDerivative
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BKReal_PiSys_Kunr_le_field
import Theorems.hex_60.hex_d9.Thm_GlobalTheory_BKReal_PiSys_pi_mem_field
import Theorems.hex_cc.hex_a4.Thm_GlobalTheory_Decompl_Near_pow_mul
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.PFlat.div_self



set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK Matrix
open scoped Formalism.Per
open GlobalTheory GlobalTheory.BKReal
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} [NeZero a] {e : ℕ} [NeZero e]
  {O K : Type} [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
  (t : Wq l a →ₐ[ℤ_[l]] O) (ϖ : PiSys l e)
  {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
variable (a)
namespace GlobalTheory.BKReal
namespace PiSys
theorem _root_.solution (he : e ∣ l ^ a - 1) : IsGalois ℚ_[l] ↥(ϖ.field a).1 := by
  have : Normal ℚ_[l] ↥(ϖ.field a).1 := by
    refine IntermediateField.normal_iff_forall_map_le'.2 fun g => ?_
    rw [IntermediateField.map_le_iff_le_comap]
    refine sup_le (IntermediateField.adjoin_le_iff.2 fun x hx => ?_) (IntermediateField.adjoin_le_iff.2 ?_)
    · exact ϖ.Kunr_le_field a (IntermediateField.subset_adjoin _ _
        (show g x ^ l ^ a = g x by rw [← map_pow, show x ^ l ^ a = x from hx]))
    · rintro _ rfl
      have h1 : (g (ϖ.seq 0) / ϖ.seq 0) ^ e = 1 := by
        rw [div_pow, ← map_pow, ϖ.seq_zero, map_neg, map_natCast,
          div_self (neg_ne_zero.2 (Nat.cast_ne_zero.2 hl.out.ne_zero))]
      obtain ⟨k, hk⟩ := he
      have h2 : g (ϖ.seq 0) / ϖ.seq 0 ∈ Kunr l a := IntermediateField.subset_adjoin _ _
        (show _ ^ l ^ a = _ by
          rw [← Nat.sub_add_cancel (one_lt_pow_l l a).le, pow_succ, hk, pow_mul, h1, one_pow, one_mul])
      have h3 := mul_mem (ϖ.Kunr_le_field a h2) (ϖ.pi_mem_field a)
      rwa [div_mul_cancel₀ _ (ϖ.seq_ne_zero 0)] at h3
  exact {}
end PiSys
end GlobalTheory.BKReal

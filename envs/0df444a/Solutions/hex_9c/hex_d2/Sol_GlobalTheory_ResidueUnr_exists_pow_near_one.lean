-- Prove2me | solution 1 for GlobalTheory.ResidueUnr.exists_pow_near_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:38:55.470923+00:00
-- url     : https://prove2.me/submissions/88b518ef-6c8e-4f27-bf10-61fe71c381b8

import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_8b.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementC
import Definitions.hex_02.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementK
import Definitions.hex_b2.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsUnramifiedNearIntegralComplexPadic
import Theorems.hex_12.hex_61.Thm_GlobalTheory_ResidueUnr_norm_aeval_lt
import Theorems.hex_fb.hex_47.Thm_GlobalTheory_ResidueUnr_exists_monic
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM
noncomputable section
open GlobalTheory GlobalTheory.ResidueUnr
open Polynomial
local notation "PX" => (Polynomial.X)
local notation "PC" => (Polynomial.C)
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.ResidueUnr
theorem _root_.solution (x : PadicAlgCl l) (hx : ‖x‖ = 1) :
    ∃ m : ℕ, 0 < m ∧ ‖x ^ m - 1‖ < 1 := by
  obtain ⟨q, hqm, hq⟩ := exists_monic x hx.le
  have hq1 : q ≠ 1 := by rintro rfl; simp at hq
  set d := q.natDegree
  let r : ℕ → ℤ_[l][X] := fun k => (PX ^ k) %ₘ q
  have hr : ∀ k, aeval x (r k) = x ^ k := by
    intro k
    have h := congrArg (aeval x) (modByMonic_add_div (PX ^ k : ℤ_[l][X]) q)
    simpa [hq] using h
  have hdeg : ∀ k, (r k).natDegree < d := fun k => natDegree_modByMonic_lt _ hqm hq1
  let F : ℕ → (Fin d → ZMod l) := fun k i => PadicInt.toZMod ((r k).coeff i)
  obtain ⟨i, j, hij, hF⟩ := Finite.exists_ne_map_eq_of_infinite F
  have key : ∀ a b : ℕ, F a = F b → a < b → ∃ m : ℕ, 0 < m ∧ ‖x ^ m - 1‖ < 1 := by
    intro a b hab hlt
    have hsm : ‖x ^ b - x ^ a‖ < 1 := by
      rw [← hr b, ← hr a, ← map_sub]
      apply norm_aeval_lt x hx.le
      ext n
      rw [Polynomial.coeff_map, Polynomial.coeff_sub, map_sub, Polynomial.coeff_zero]
      by_cases hn : n < d
      · have := congrFun hab ⟨n, hn⟩
        rw [sub_eq_zero]
        exact this.symm
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hdeg b) (not_lt.1 hn)),
          coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hdeg a) (not_lt.1 hn))]
        simp
    refine ⟨b - a, Nat.sub_pos_of_lt hlt, ?_⟩
    have e : x ^ b - x ^ a = x ^ a * (x ^ (b - a) - 1) := by
      rw [mul_sub, ← pow_add, Nat.add_sub_cancel' hlt.le, mul_one]
    rw [e, norm_mul, norm_pow, hx, one_pow, one_mul] at hsm
    exact hsm
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j hF h
  · exact key j i hF.symm h
end GlobalTheory.ResidueUnr

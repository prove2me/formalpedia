-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.FunEq.coeff_mul_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:49:23.678128+00:00
-- url     : https://prove2.me/submissions/4ca8da3a-bbbb-43f0-af77-5043d71b5a16

import Definitions.hex_9e.hex_44.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroRestrictPoints
import Definitions.hex_f5.hex_f4.Def_Formalism_LocalToGlobal_CharacterGerms_IndexRaiseFirst
import Theorems.hex_56.hex_50.Thm_Formalism_L2_FormalSeriesBounds_FunEq_index_raise_first
import Theorems.hex_68.hex_75.Thm_Formalism_L2_FormalSeriesBounds_FunEq_coeff_free
import Theorems.hex_5b.hex_2c.Thm_Formalism_L2_FormalSeriesBounds_FunEq_x_le
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt


section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds.FunEq
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ} {V : VF C}
private theorem mm_add_of_mm_of_mm {V : VF C} {a b : C} (ha : V.MM a) (hb : V.MM b) : V.MM (a + b) := by
  unfold VF.MM at *
  exact lt_of_lt_of_le (lt_min ha hb) (AddValuation.map_add _ _ _)
private theorem mm_finset_sum_of_forall_mm {V : VF C} {ι : Type} (s : Finset ι) (a : ι → C) (h : ∀ i ∈ s, V.MM (a i)) :
    V.MM (∑ i ∈ s, a i) := by
  refine Finset.sum_induction a (fun x => V.MM x) (fun x y hx hy => mm_add_of_mm_of_mm hx hy) ?_ h
  unfold VF.MM
  rw [AddValuation.map_zero, ← WithTop.coe_zero]
  exact WithTop.coe_lt_top _
private theorem mm_zero' : V.MM (0 : C) := by
  unfold VF.MM
  rw [AddValuation.map_zero, ← WithTop.coe_zero]
  exact WithTop.coe_lt_top _
private theorem mm_mul_of_mm_of_ge_zero {a b : C} (ha : V.MM a) (hb : V.Ge 0 b) : V.MM (a * b) := by
  unfold VF.MM at *
  unfold VF.Ge at hb
  rw [AddValuation.map_mul]
  have hb' : (0 : WithTop ℝ) ≤ V.v b := by simpa using hb
  exact lt_of_lt_of_le ha (le_add_of_nonneg_right hb')
end Formalism.L2.FormalSeriesBounds.FunEq
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.FunEq
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ} {V : VF C}
namespace Formalism.L2.FormalSeriesBounds.FunEq
theorem _root_.solution {f g : PS C 3 dd} (hf : IntS V f) (hg : IntS V g) (hfF : FrobX V f) (hgF : FrobX V g)
    (hf1 : ev (rz 2) f = 1) (hg1 : ev (rz 2) g = 1) (i : Fin dd) (γ : Fin 2 × Fin dd →₀ ℕ) :
    V.MM (coeff (ix i V.l γ) (f * g) - coeff (ix i V.l γ) f - coeff (ix i V.l γ) g) := by
  classical
  unfold FrobX at hfF hgF
  set N := ix i V.l γ with hN
  have hN0 : N ≠ 0 := by
    intro h
    have h2 := congrArg (fun p => p ((0 : Fin 3), i)) h
    simp [hN, index_raise_first] at h2
    exact V.l_prime.ne_zero h2
  have hf0 : coeff 0 f = 1 := by
    have := coeff_free hf1 (p := 0) (fun j => rfl)
    simpa using this
  have hg0 : coeff 0 g = 1 := by
    have := coeff_free hg1 (p := 0) (fun j => rfl)
    simpa using this
  rw [MvPowerSeries.coeff_mul]
  have h1 : ((0 : Fin 3 × Fin dd →₀ ℕ), N) ∈ Finset.HasAntidiagonal.antidiagonal N := by
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    simp
  have h2 : (N, (0 : Fin 3 × Fin dd →₀ ℕ)) ∈ (Finset.HasAntidiagonal.antidiagonal N).erase (0, N) := by
    rw [Finset.mem_erase]
    refine ⟨fun h => hN0 (congrArg Prod.fst h), ?_⟩
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    simp
  rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ h2]
  dsimp only
  rw [hf0, hg0, one_mul, mul_one]
  have e : ∀ A B S : C, A + (B + S) - B - A = S := by
    intros
    ring
  rw [e]
  apply mm_finset_sum_of_forall_mm
  intro x hx
  obtain ⟨hne2, hx'⟩ := Finset.mem_erase.mp hx
  obtain ⟨hne1, hx''⟩ := Finset.mem_erase.mp hx'
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx''
  have ha : x.1 ≤ N := by
    rw [← hsum]
    exact le_self_add
  have hb : x.2 ≤ N := by
    rw [← hsum]
    exact le_add_self
  have ha0 : x.1 ≠ 0 := by
    intro h
    apply hne1
    refine Prod.ext h ?_
    show x.2 = N
    rw [← hsum, h, zero_add]
  have hb0 : x.2 ≠ 0 := by
    intro h
    apply hne2
    refine Prod.ext ?_ h
    show x.1 = N
    rw [← hsum, h, add_zero]
  have hxa : ∀ j, j ≠ i → x.1 ((0 : Fin 3), j) = 0 := fun j hj => x_le i γ ha j hj
  have hxb : ∀ j, j ≠ i → x.2 ((0 : Fin 3), j) = 0 := fun j hj => x_le i γ hb j hj
  have hti : x.1 ((0 : Fin 3), i) + x.2 ((0 : Fin 3), i) = V.l := by
    have h3 := congrArg (fun p => p ((0 : Fin 3), i)) hsum
    simp only [Finsupp.add_apply] at h3
    rw [h3, hN, index_raise_first, if_pos rfl]
  by_cases hd : V.l ∣ x.1 ((0 : Fin 3), i)
  · obtain ⟨q, hq⟩ := hd
    rcases q with _ | _ | q
    · have hfree : ∀ j, x.1 ((0 : Fin 3), j) = 0 := by
        intro j
        by_cases hj : j = i
        · rw [hj]
          simpa using hq
        · exact hxa j hj
      rw [coeff_free hf1 hfree, if_neg ha0, zero_mul]
      exact mm_zero'
    · have hfree : ∀ j, x.2 ((0 : Fin 3), j) = 0 := by
        intro j
        by_cases hj : j = i
        · rw [hj]
          simp at hq
          omega
        · exact hxb j hj
      rw [coeff_free hg1 hfree, if_neg hb0, mul_zero]
      exact mm_zero'
    · exfalso
      nlinarith [V.l_prime.pos]
  · exact mm_mul_of_mm_of_ge_zero (hfF x.1 ⟨i, hd⟩) (hg x.2)
end Formalism.L2.FormalSeriesBounds.FunEq

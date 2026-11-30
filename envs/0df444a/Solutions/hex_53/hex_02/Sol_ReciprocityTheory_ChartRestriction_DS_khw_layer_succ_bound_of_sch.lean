-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.khw_layer_succ_bound_of_sch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T21:34:23.217377+00:00
-- url     : https://prove2.me/submissions/cbe2f24a-85e0-47d8-903b-ca26dc369f30

import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
import Definitions.hex_c0.hex_bd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_SchForm
import Theorems.hex_c4.hex_14.Thm_ReciprocityTheory_ChartRestriction_DS_phi_Wm_position_of_sch
import Theorems.hex_e1.hex_d8.Thm_ReciprocityTheory_ChartRestriction_DS_bAct_isGlRep
import Theorems.hex_76.hex_54.Thm_ReciprocityTheory_ChartRestriction_DS_bochner_ineq
import Theorems.hex_a3.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_khw_big_weight
import Theorems.hex_d3.hex_c9.Thm_ReciprocityTheory_ChartRestriction_DS_lift_layer
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_numRho_cardR
import Theorems.hex_fd.hex_70.Thm_ReciprocityTheory_ChartRestriction_DS_position_perp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Finset
namespace ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
section SchForm
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {ε : Fin n → Bool}
  {E : Fin n → Fin n → Module.End ℂ M} {V : Submodule ℂ M} {lam : Fin n → ℝ}
private theorem sum_pairs_sub_eq_sum_mul_count_diff (P : Fin n → Fin n → Prop) [DecidableRel P]
    (hP : ∀ c d, P c d ↔ P d c) (ν : Fin n → ℝ) :
    ∑ c, ∑ d, (if c < d ∧ P c d then ν c - ν d else 0) =
      ∑ c, ν c * ((∑ d, if c < d ∧ P c d then (1 : ℝ) else 0) -
        ∑ d, if d < c ∧ P c d then (1 : ℝ) else 0) := by
  have h1 : ∀ c d, (if c < d ∧ P c d then ν c - ν d else 0) =
      (if c < d ∧ P c d then ν c else 0) - (if c < d ∧ P c d then ν d else 0) := by
    intro c d
    split_ifs <;> ring
  simp only [h1, Finset.sum_sub_distrib]
  have h2 : ∑ c, ∑ d, (if c < d ∧ P c d then ν d else 0) =
      ∑ c, ∑ d, (if d < c ∧ P c d then ν c else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))
    by_cases hdc : d < c
    · by_cases hp : P c d
      · rw [if_pos ⟨hdc, (hP c d).mp hp⟩, if_pos ⟨hdc, hp⟩]
      · rw [if_neg (fun h => hp ((hP c d).mpr h.2)), if_neg (fun h => hp h.2)]
    · rw [if_neg (fun h => hdc h.1), if_neg (fun h => hdc h.1)]
  rw [h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl (fun d _ => ?_) <;> split_ifs <;> ring
private theorem sum_pairs_eq_casValK (μ : Fin n → ℝ) :
    ∑ a, ∑ b, ((if a = b then μ a ^ 2 else 0) + (if a < b ∧ ε b = ε a then μ a - μ b else 0)) =
      casValK ε μ := by
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [sum_pairs_sub_eq_sum_mul_count_diff (fun c d => ε d = ε c) (fun c d => eq_comm) μ]
  simp only [casValK, nsq, dot, Pi.add_apply, rhoC, numRho_cardR]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  ring
private theorem casimirK_apply_isKHWVec_of_isGlRep {X : Type*} [AddCommGroup X] [Module ℂ X]
    {A : Fin n → Fin n → Module.End ℂ X} (hA : IsGlRep A) {μ : Fin n → ℝ} {w : X}
    (hw : IsKHWVec ε A μ w) : casimirK ε A w = (casValK ε μ : ℂ) • w := by
  have hterm : ∀ a b, (if ε b = ε a then A a b (A b a w) else 0) =
      (((if a = b then μ a ^ 2 else 0) + (if a < b ∧ ε b = ε a then μ a - μ b else 0) : ℝ) : ℂ) • w := by
    intro a b
    rcases lt_trichotomy a b with h | rfl | h
    · by_cases hab : ε b = ε a
      · have hc := congrArg (fun T : Module.End ℂ X => T w) (hA a b b a)
        simp only [LinearMap.sub_apply, Module.End.mul_apply, if_true] at hc
        rw [hw.2 a b h hab.symm, map_zero, sub_zero, hw.1 a, hw.1 b] at hc
        rw [if_pos hab, hc, if_neg (ne_of_lt h), if_pos ⟨h, hab⟩]
        simp [sub_smul]
      · rw [if_neg hab, if_neg (ne_of_lt h), if_neg (fun h' => hab h'.2)]
        simp
    · rw [if_pos rfl, hw.1 a, map_smul, hw.1 a, smul_smul]
      simp [sq]
    · by_cases hab : ε b = ε a
      · rw [if_pos hab, hw.2 b a h hab, map_zero, if_neg (ne_of_gt h),
          if_neg (fun h' => (lt_asymm h) h'.1)]
        simp
      · rw [if_neg hab, if_neg (ne_of_gt h), if_neg (fun h' => hab h'.2)]
        simp
  have hsum : casimirK ε A w = ∑ a, ∑ b, (if ε b = ε a then A a b (A b a w) else 0) := by
    simp only [casimirK, LinearMap.sum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    split_ifs <;> simp
  rw [hsum]
  simp only [hterm, ← Finset.sum_smul]
  congr 1
  rw [← sum_pairs_eq_casValK μ]
  push_cast
  rfl
end SchForm
end ReciprocityTheory.ChartRestriction.DS
end
end

set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {ε : Fin n → Bool}
  {E : Fin n → Fin n → Module.End ℂ M} {V : Submodule ℂ M} {lam : Fin n → ℝ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hE : IsGlRep E) (hU : IsInfUnitary ε E)
    (hV : IsKIrrHW ε E (lowK ε lam) V) (hSch : ∀ x ∈ Wm ε E V, phi E 1 x = 0)
    (hmono : StrictAnti lam) {h : ℝ} (hh : GapAtLeast ε lam h)
    (hbig : (n : ℝ) * (pOf ε : ℝ) * (qOf ε : ℝ) + 1 < h) (k : ℕ) {μ : Fin n → ℝ} {w : M}
    (hw : w ∈ layer ε E V (k + 1)) (hperp : ∀ u ∈ layer ε E V k, inner ℂ u w = 0)
    (hw0 : w ≠ 0) (hμ : IsKHWVec ε E μ w) :
    IsNCSum ε (k + 1) (μ - lowK ε lam) ∧
      casValK ε (lowK ε lam) + 2 * ((k : ℝ) + 1) * (h - n + 1) ≤ casValK ε μ := by
  obtain ⟨P, hPm, hP0, hPk, hPperp⟩ := lift_layer hE hU hV.1 hV.2.1 hw hperp hμ hw0
  have hposition : ∀ i κ, slice i κ P ∈ Wp ε E V := by
    intro i
    exact position_perp hE hU hV hmono hh hbig i hPm
      (fun F hF hsl => hPperp F hF (phi_Wm_position_of_sch hE hV hSch i hF hsl))
  have hB := bochner_ineq hE hU hV hmono hh hbig hPm hposition
  have hre : RCLike.re (inner ℂ ((casValK ε μ : ℂ) • P) P) = casValK ε μ * ‖P‖ ^ 2 := by
    rw [inner_smul_left, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  rw [casimirK_apply_isKHWVec_of_isGlRep (bAct_isGlRep hE (k + 1)) hPk, hre] at hB
  have hpos : 0 < ‖P‖ ^ 2 := pow_pos (norm_pos_iff.mpr hP0) 2
  refine ⟨khw_big_weight hE hV hPm hP0 hPk, ?_⟩
  have h2 := le_of_mul_le_mul_right hB hpos
  push_cast at h2
  linarith
end ReciprocityTheory.ChartRestriction.DS

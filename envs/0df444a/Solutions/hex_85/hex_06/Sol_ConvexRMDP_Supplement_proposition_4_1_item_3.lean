-- Prove2me | solution 1 for ConvexRMDP.Supplement.proposition_4_1_item_3
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T00:39:33.166178+00:00
-- url     : https://prove2.me/submissions/0d1e541e-6ce9-4417-938a-229ec25ba50b

import Definitions.hex_23.hex_56.Def_ConvexRMDP_RMDP_regOp
import Definitions.hex_e4.hex_8b.Def_ConvexRMDP_Supplement_robustOp
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open ConvexRMDP ConvexRMDP.Supplement

theorem aux_item2 {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : RMDP S A) (b : ℝ) (hb : 0 < b) (v : S → ℝ) (s : S) :
    M.regOp b v s ≤ robustOp M v s ∧
      robustOp M v s ≤ M.regOp b v s + Real.log (Fintype.card A) / b := by
  classical
  set n : ℝ := (Fintype.card A : ℝ) with hn
  have npos : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  set q : A → ℝ := fun a => M.r s a + M.γ * M.worst v s a with hq
  have hrob : robustOp M v s = Finset.univ.sup' Finset.univ_nonempty q := rfl
  have klnn : ∀ π ∈ stdSimplex ℝ A, 0 ≤ kl π (fun _ => 1 / n) := by
    intro π hπ
    unfold kl
    have step : ∀ a, π a - 1/n ≤ π a * Real.log (π a / (1/n)) := by
      intro a
      rcases eq_or_lt_of_le (hπ.1 a) with h | h
      · rw [← h]; simp only [zero_mul, zero_sub, Left.neg_nonpos_iff]; positivity
      · have hpos : 0 < π a / (1/n) := div_pos h (by positivity)
        have := Real.one_sub_inv_le_log_of_pos hpos
        have h2 := mul_le_mul_of_nonneg_left this h.le
        have e : π a * (1 - (π a / (1/n))⁻¹) = π a - 1/n := by
          field_simp
        rw [e] at h2; exact h2
    have := Finset.sum_le_sum (s := Finset.univ) (fun a _ => step a)
    rw [Finset.sum_sub_distrib, hπ.2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn,
      mul_one_div_cancel npos.ne', sub_self] at this
    exact this
  have ub : ∀ x ∈ ((fun π : A → ℝ => ∑ a, π a * q a - kl π (fun _ => 1 / n) / b) '' stdSimplex ℝ A),
      x ≤ robustOp M v s := by
    rintro x ⟨π, hπ, rfl⟩
    have h1 : ∑ a, π a * q a ≤ ∑ a, π a * robustOp M v s :=
      Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left
        (by rw [hrob]; exact Finset.le_sup' q (Finset.mem_univ a)) (hπ.1 a))
    rw [← Finset.sum_mul, hπ.2, one_mul] at h1
    have h2 : 0 ≤ kl π (fun _ => 1 / n) / b := div_nonneg (klnn π hπ) hb.le
    show ∑ a, π a * q a - kl π (fun _ => 1 / n) / b ≤ robustOp M v s
    linarith
  have hreg : M.regOp b v s = sSup ((fun π : A → ℝ => ∑ a, π a * q a - kl π (fun _ => 1 / n) / b) '' stdSimplex ℝ A) := rfl
  obtain ⟨a0, _, ha0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty q
  have hδ : (Pi.single a0 (1:ℝ) : A → ℝ) ∈ stdSimplex ℝ A := single_mem_stdSimplex ℝ a0
  have val : ∑ a, (Pi.single a0 (1:ℝ) : A → ℝ) a * q a - kl (Pi.single a0 (1:ℝ)) (fun _ => 1 / n) / b
      = q a0 - Real.log n / b := by
    unfold kl
    rw [Finset.sum_eq_single a0, Finset.sum_eq_single a0]
    · simp
    · intro a _ ha; simp [Pi.single_eq_of_ne ha]
    · simp
    · intro a _ ha; simp [Pi.single_eq_of_ne ha]
    · simp
  constructor
  · rw [hreg]
    exact csSup_le ⟨_, ⟨_, hδ, rfl⟩⟩ ub
  · have hbdd : BddAbove ((fun π : A → ℝ => ∑ a, π a * q a - kl π (fun _ => 1 / n) / b) '' stdSimplex ℝ A) :=
      ⟨_, ub⟩
    have := le_csSup hbdd ⟨_, hδ, rfl⟩
    rw [← hreg] at this
    beta_reduce at this
    rw [val] at this
    rw [hrob, ha0]
    linarith
end

namespace ConvexRMDP

namespace Supplement

/-- **Proposition 4.1, item 3** (Grand-Clément & Petrik, arXiv:2209.10187v2, p.11; proof in App. B,
pp.27–28). When `ν_{sa} = 1/|A|`, let `ṽ⋆ ∈ ℝ^S` be the unique fixed point of `T̃` and `v⋆ ∈ ℝ^S` the
unique fixed point of `T`. Then `ṽ⋆_s ≤ v⋆_s ≤ ṽ⋆_s + log(|A|)/(b(1−γ))` for all `s ∈ S`.

**Formalization Note.** The statement holds for every fixed point `ṽ⋆` of `T̃ = RMDP.regOp` and every
fixed point `v⋆` of `T = robustOp` (each operator is a `γ`-contraction, so these are the unique fixed
points). `A` is nonempty and `b > 0`. -/
theorem _root_.solution {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : RMDP S A) (b : ℝ) (hb : 0 < b) (vt vs : S → ℝ)
    (hvt : M.regOp b vt = vt) (hvs : robustOp M vs = vs) (s : S) :
    vt s ≤ vs s ∧ vs s ≤ vt s + Real.log (Fintype.card A) / (b * (1 - M.γ))  := by
  have : Nonempty S := ⟨s⟩
  have bd : ∀ (v : S → ℝ) (s : S) (a : A), BddBelow ((fun p : S → ℝ => ∑ s', p s' * v s') '' M.U s a) := by
    intro v s a
    refine ⟨-∑ s', |v s'|, ?_⟩
    rintro x ⟨p, hp, rfl⟩
    have hs := M.U_subset s a hp
    show -∑ s', |v s'| ≤ ∑ s', p s' * v s'
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have p1 : p i ≤ 1 := by
      rw [← hs.2]; exact Finset.single_le_sum (fun j _ => hs.1 j) (Finset.mem_univ i)
    have h1 := mul_le_mul_of_nonneg_left (neg_abs_le (v i)) (hs.1 i)
    have h2 := mul_le_mul_of_nonneg_right p1 (abs_nonneg (v i))
    nlinarith
  have wshift : ∀ (v w : S → ℝ) (c : ℝ), (∀ x, v x ≤ w x + c) → ∀ s a, M.worst v s a ≤ M.worst w s a + c := by
    intro v w c h s a
    have : M.worst v s a - c ≤ M.worst w s a := by
      unfold ConvexRMDP.RMDP.worst
      refine le_csInf ((M.U_nonempty s a).image _) ?_
      rintro x ⟨p, hp, rfl⟩
      have hs := M.U_subset s a hp
      have h1 := csInf_le (bd v s a) ⟨p, hp, rfl⟩
      have h2 : ∑ s', p s' * v s' ≤ ∑ s', p s' * (w s' + c) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hs.1 i))
      have h3 : ∑ s', p s' * (w s' + c) = ∑ s', p s' * w s' + c := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hs.2, one_mul]
      linarith
    linarith
  have rshift : ∀ (v w : S → ℝ) (c : ℝ), (∀ x, v x ≤ w x + c) → ∀ s,
      ConvexRMDP.Supplement.robustOp M v s ≤ ConvexRMDP.Supplement.robustOp M w s + M.γ * c := by
    intro v w c h s
    unfold ConvexRMDP.Supplement.robustOp
    refine Finset.sup'_le _ _ (fun a _ => ?_)
    have h1 := mul_le_mul_of_nonneg_left (wshift v w c h s a) M.γ_pos.le
    have h2 := Finset.le_sup' (fun a => M.r s a + M.γ * M.worst w s a) (Finset.mem_univ a)
    nlinarith
  have g1 : 0 < 1 - M.γ := by linarith [M.γ_lt_one]
  constructor
  · obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ (fun x => vt x - vs x) Finset.univ_nonempty
    set d := vt x - vs x with hd
    have h : ∀ y, vt y ≤ vs y + d := fun y => by
      have := hx y (Finset.mem_univ y); linarith
    have h1 := (aux_item2 M b hb vt x).1
    rw [congrFun hvt x] at h1
    have h2 := rshift vt vs d h x
    rw [congrFun hvs x] at h2
    have : d ≤ M.γ * d := by linarith
    have : d ≤ 0 := by
      by_contra hc
      push Not at hc
      nlinarith
    linarith [h s]
  · obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ (fun x => vs x - vt x) Finset.univ_nonempty
    set d := vs x - vt x with hd
    have h : ∀ y, vs y ≤ vt y + d := fun y => by
      have := hx y (Finset.mem_univ y); linarith
    have h1 := (aux_item2 M b hb vt x).2
    rw [congrFun hvt x] at h1
    have h2 := rshift vs vt d h x
    rw [congrFun hvs x] at h2
    have h3 : d ≤ Real.log (Fintype.card A) / b + M.γ * d := by linarith
    have h4 : d ≤ Real.log (Fintype.card A) / (b * (1 - M.γ)) := by
      rw [← div_div, le_div_iff₀ g1]
      nlinarith
    linarith [h s]


end Supplement

end ConvexRMDP


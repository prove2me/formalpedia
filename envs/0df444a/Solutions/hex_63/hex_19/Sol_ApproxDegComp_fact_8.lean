-- Prove2me | solution 1 for ApproxDegComp.fact_8
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:33:49.912498+00:00
-- url     : https://prove2.me/submissions/9f447c36-7aac-4945-acb6-5d52d2414b33

import Mathlib
import Definitions.hex_64.hex_46.Def_ApproxDegComp_approxDeg

open ApproxDegComp
open scoped Pointwise

namespace P2M_6319bab8

open MvPolynomial

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- indicator polynomial of a cube point -/
noncomputable def indPoly (y : ι → Bool) : MvPolynomial ι ℝ :=
  ∏ i, (if y i then X i else 1 - X i)

theorem eval_indPoly (x y : ι → Bool) :
    MvPolynomial.eval (cubePt x) (indPoly y) = if x = y then 1 else 0 := by
  unfold indPoly
  rw [map_prod]
  have h : ∀ i, MvPolynomial.eval (cubePt x) (if y i then X i else 1 - X i : MvPolynomial ι ℝ) =
      if x i = y i then 1 else 0 := by
    intro i
    cases hx : x i <;> cases hy : y i <;> simp [cubePt, hx, boolToReal]
  simp_rw [h]
  rw [Finset.prod_boole]
  simp [funext_iff]

/-- exact interpolation polynomial of a Boolean function on the cube -/
noncomputable def interp (g : (ι → Bool) → Bool) : MvPolynomial ι ℝ :=
  ∑ y, C (boolToReal (g y)) * indPoly y

theorem eval_interp (g : (ι → Bool) → Bool) (x : ι → Bool) :
    MvPolynomial.eval (cubePt x) (interp g) = boolToReal (g x) := by
  unfold interp
  rw [map_sum]
  simp [eval_indPoly]

theorem approxDeg_mem (g : (ι → Bool) → Bool) :
    ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ approxDeg g ∧ IsApprox (1/3) g p := by
  have hne : {d : ℕ | ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ d ∧ IsApprox (1/3) g p}.Nonempty := by
    refine ⟨(interp g).totalDegree, interp g, le_rfl, ?_⟩
    intro x
    rw [eval_interp]
    norm_num
  exact Nat.sInf_mem hne

theorem approxDeg_le (g : (ι → Bool) → Bool) (p : MvPolynomial ι ℝ) (hp : IsApprox (1/3) g p) :
    approxDeg g ≤ p.totalDegree :=
  Nat.sInf_le ⟨p, le_rfl, hp⟩

/-- evaluations of polynomials of degree `< d` -/
noncomputable def lowDeg (d : ℕ) (hd : 0 < d) : Submodule ℝ ((ι → Bool) → ℝ) where
  carrier := {v | ∃ p : MvPolynomial ι ℝ, p.totalDegree < d ∧
    v = fun x => MvPolynomial.eval (cubePt x) p}
  add_mem' := by
    rintro a b ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    refine ⟨p + q, lt_of_le_of_lt (totalDegree_add p q) (max_lt hp hq), ?_⟩
    funext x
    simp
  zero_mem' := ⟨0, by simpa using hd, by funext x; simp⟩
  smul_mem' := by
    rintro c a ⟨p, hp, rfl⟩
    refine ⟨c • p, lt_of_le_of_lt (totalDegree_smul_le c p) hp, ?_⟩
    funext x
    simp

end P2M_6319bab8

open P2M_6319bab8

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (g : (ι → Bool) → Bool) (hg : ∃ x y, g x ≠ g y) (d : ℕ) :
    d ≤ approxDeg g ↔ ∃ ψ : (ι → Bool) → ℝ, ∑ x, |ψ x| = 1 ∧
      (∀ p : MvPolynomial ι ℝ, p.totalDegree < d →
        ∑ x, ψ x * MvPolynomial.eval (cubePt x) p = 0) ∧
      1 / 3 < ∑ x, ψ x * boolToReal (g x) := by
  constructor
  · intro hd
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · -- `d = 0`: a point mass at a point where `g` is true
      subst hd0
      obtain ⟨x, y, hxy⟩ := hg
      have hz : ∃ z, g z = true := by
        cases hgx : g x
        · cases hgy : g y
          · rw [hgx, hgy] at hxy; exact absurd rfl hxy
          · exact ⟨y, hgy⟩
        · exact ⟨x, hgx⟩
      obtain ⟨z, hz⟩ := hz
      refine ⟨fun w => if w = z then 1 else 0, ?_, ?_, ?_⟩
      · have habs : ∀ w : ι → Bool, |(if w = z then (1:ℝ) else 0)| = if w = z then 1 else 0 := by
          intro w
          split_ifs <;> simp
        simp only [habs]
        simp
      · intro p hp
        exact absurd hp (Nat.not_lt_zero _)
      · simp [hz]
        norm_num
    · -- `d ≥ 1`: Hahn–Banach separation of `g` from `W + B(1/3)`
      let V := (ι → Bool) → ℝ
      let gv : V := fun x => boolToReal (g x)
      let W : Submodule ℝ V := lowDeg d hdpos
      let S : Set V := (W : Set V) + Metric.closedBall (0 : V) (1/3)
      have hconv : Convex ℝ S := W.convex.add (convex_closedBall 0 (1/3))
      have hclosed : IsClosed S :=
        (W.closed_of_finiteDimensional).add_right_of_isCompact (isCompact_closedBall 0 (1/3))
      have hgS : gv ∉ S := by
        rintro ⟨w, hw, b, hb, hwb⟩
        obtain ⟨p, hpd, rfl⟩ := hw
        have happ : IsApprox (1/3) g p := by
          intro x
          have hbx := (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/3)).1
            (mem_closedBall_zero_iff.1 hb) x
          have hbx' : b x = boolToReal (g x) - MvPolynomial.eval (cubePt x) p := by
            have := congrFun hwb x
            change MvPolynomial.eval (cubePt x) p + b x = boolToReal (g x) at this
            linarith
          rw [Real.norm_eq_abs, hbx'] at hbx
          rw [abs_sub_comm]
          exact hbx
        have := approxDeg_le g p happ
        omega
      obtain ⟨f, u, hfS, hfg⟩ := geometric_hahn_banach_closed_point hconv hclosed hgS
      let φ : (ι → Bool) → ℝ := fun x => f (Pi.single x 1)
      have hf : ∀ v : V, f v = ∑ x, φ x * v x := by
        intro v
        conv_lhs => rw [pi_eq_sum_univ' v]
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro x _
        rw [map_smul, smul_eq_mul, mul_comm]
      have hW : ∀ w ∈ W, f w = 0 := by
        intro w hw
        by_contra hne
        have hmem : ((u + 1) / f w) • w + 0 ∈ S :=
          Set.add_mem_add (W.smul_mem _ hw) (Metric.mem_closedBall_self (by norm_num : (0:ℝ) ≤ 1/3))
        have := hfS _ hmem
        rw [add_zero, map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at this
        linarith
      let b : V := fun x => if 0 ≤ φ x then 1/3 else -1/3
      have hb : b ∈ Metric.closedBall (0:V) (1/3) := by
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
        intro x
        simp only [b]
        split_ifs <;> norm_num
      have hfb : f b = (1/3) * ∑ x, |φ x| := by
        rw [hf, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        simp only [b]
        split_ifs with h
        · rw [abs_of_nonneg h]; ring
        · rw [abs_of_neg (lt_of_not_ge h)]; ring
      have hb' : f b < u := by
        apply hfS
        have := Set.add_mem_add W.zero_mem hb
        rw [zero_add] at this
        exact this
      have hfgv : f gv = ∑ x, φ x * boolToReal (g x) := hf gv
      set L := ∑ x, |φ x| with hLdef
      have hL0 : 0 ≤ L := Finset.sum_nonneg (fun x _ => abs_nonneg (φ x))
      have hL : 0 < L := by
        rcases hL0.lt_or_eq with h | h
        · exact h
        · exfalso
          have hφ : ∀ x, φ x = 0 := by
            intro x
            have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => abs_nonneg (φ x))).1 h.symm x
              (Finset.mem_univ x)
            exact abs_eq_zero.1 this
          have h0 : f gv = 0 := by rw [hfgv]; simp [hφ]
          rw [hfb, ← h] at hb'
          linarith
      refine ⟨fun x => φ x / L, ?_, ?_, ?_⟩
      · simp_rw [abs_div, abs_of_pos hL, ← Finset.sum_div]
        exact div_self hL.ne'
      · intro p hp
        have := hW (fun x => MvPolynomial.eval (cubePt x) p) ⟨p, hp, rfl⟩
        rw [hf] at this
        simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, this, zero_div]
      · simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
        rw [lt_div_iff₀ hL]
        linarith
  · rintro ⟨ψ, h1, h2, h3⟩
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨p, hpdeg, hpapp⟩ := approxDeg_mem g
    have h0 := h2 p (lt_of_le_of_lt hpdeg hlt)
    have key : ∑ x, ψ x * boolToReal (g x) ≤ 1/3 := by
      calc ∑ x, ψ x * boolToReal (g x)
          = ∑ x, ψ x * (boolToReal (g x) - MvPolynomial.eval (cubePt x) p) := by
             simp only [mul_sub, Finset.sum_sub_distrib, h0, sub_zero]
        _ ≤ ∑ x, |ψ x| * (1/3) := by
             apply Finset.sum_le_sum
             intro x _
             calc ψ x * (boolToReal (g x) - MvPolynomial.eval (cubePt x) p)
                 ≤ |ψ x * (boolToReal (g x) - MvPolynomial.eval (cubePt x) p)| := le_abs_self _
               _ = |ψ x| * |boolToReal (g x) - MvPolynomial.eval (cubePt x) p| := abs_mul _ _
               _ ≤ |ψ x| * (1/3) := by
                  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
                  rw [abs_sub_comm]
                  exact hpapp x
        _ = 1/3 := by rw [← Finset.sum_mul, h1, one_mul]
    linarith

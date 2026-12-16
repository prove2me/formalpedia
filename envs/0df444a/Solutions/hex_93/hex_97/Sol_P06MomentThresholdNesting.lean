-- Prove2me | solution 1 for P06MomentThresholdNesting
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-16T00:25:07.115733+00:00
-- url     : https://prove2.me/submissions/ca554046-e797-48a5-baa7-0b0300294f70

import Definitions.hex_8c.hex_45.Def_P06MomentThresholdResult
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

-- From MomentThresholdCore.lean
noncomputable section
namespace TwelveSeats.MomentThresholdCore

theorem threshold_monotone (a b k₁ k₂ : ℝ) (hab : |a-b| ≤ 2)
    (hk₂ : 0 ≤ k₂) (hk : k₂ ≤ k₁) (hk₁ : k₁ ≤ 1)
    (active : 2*k₁ < |a-k₁^2*b|) :
    2*k₂ < |a-k₂^2*b| := by
  have hk₁0 : 0 ≤ k₁ := le_trans hk₂ hk
  have hk₁lt : k₁ < 1 := by
    by_contra hn
    have e : k₁ = 1 := by linarith
    subst k₁
    norm_num at active
    linarith
  have hbound : (a-b)^2 - 4 ≤ 0 := by
    have hmul : 0 ≤ (2-|a-b|)*(2+|a-b|) :=
      mul_nonneg (by linarith) (by have := abs_nonneg (a-b); linarith)
    have heq : |a-b|^2 = (a-b)^2 := sq_abs (a-b)
    nlinarith
  have hq₁ : 0 < (a-k₁^2*b)^2 - 4*k₁^2 := by
    have hmul : 0 < (|a-k₁^2*b|-2*k₁)*(|a-k₁^2*b|+2*k₁) :=
      mul_pos (by linarith) (by have := abs_nonneg (a-k₁^2*b); linarith)
    have heq : |a-k₁^2*b|^2 = (a-k₁^2*b)^2 := sq_abs (a-k₁^2*b)
    nlinarith
  by_contra hn
  have hq₂ : (a-k₂^2*b)^2 - 4*k₂^2 ≤ 0 := by
    have hmul : 0 ≤ (2*k₂-|a-k₂^2*b|)*(2*k₂+|a-k₂^2*b|) :=
      mul_nonneg (by linarith) (by have := abs_nonneg (a-k₂^2*b); linarith)
    have heq : |a-k₂^2*b|^2 = (a-k₂^2*b)^2 := sq_abs (a-k₂^2*b)
    nlinarith
  have hdiff : 0 ≤ k₁^2-k₂^2 := by nlinarith [sq_nonneg (k₁-k₂)]
  have hone₁ : 0 ≤ 1-k₁^2 := by nlinarith [sq_nonneg (1-k₁)]
  have hone₂ : 0 < 1-k₂^2 := by nlinarith [sq_nonneg (1-k₂)]
  have hleft : 0 < (1-k₂^2)*((a-k₁^2*b)^2-4*k₁^2) := mul_pos hone₂ hq₁
  have hfirst : (1-k₁^2)*((a-k₂^2*b)^2-4*k₂^2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hone₁ hq₂
  have hsecond : (k₁^2-k₂^2)*((a-b)^2-4) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hdiff hbound
  have hthird : 0 ≤ b^2*(1-k₂^2)*(k₁^2-k₂^2)*(1-k₁^2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg b) (le_of_lt hone₂)) hdiff) hone₁
  have ident :
      (1-k₂^2)*((a-k₁^2*b)^2-4*k₁^2) =
      (1-k₁^2)*((a-k₂^2*b)^2-4*k₂^2) +
      (k₁^2-k₂^2)*((a-b)^2-4) -
      b^2*(1-k₂^2)*(k₁^2-k₂^2)*(1-k₁^2) := by ring
  linarith

theorem chebyshev_support_nesting (m : ℤ) (x k₁ k₂ : ℝ)
    (hx : |x| ≤ 1) (hk₂ : 0 ≤ k₂) (hk : k₂ ≤ k₁) (hk₁ : k₁ ≤ 1)
    (active : 2*k₁ <
      |(Polynomial.Chebyshev.U ℝ m).eval x -
        k₁^2*(Polynomial.Chebyshev.U ℝ (m-2)).eval x|) :
    2*k₂ < |(Polynomial.Chebyshev.U ℝ m).eval x -
      k₂^2*(Polynomial.Chebyshev.U ℝ (m-2)).eval x| := by
  have hpoly : 2 * Polynomial.Chebyshev.T ℝ m =
      Polynomial.Chebyshev.U ℝ m - Polynomial.Chebyshev.U ℝ (m-2) := by
    simpa using Polynomial.Chebyshev.two_mul_T_eq_U_sub_U ℝ (m-2)
  have heval : 2*(Polynomial.Chebyshev.T ℝ m).eval x =
      (Polynomial.Chebyshev.U ℝ m).eval x -
        (Polynomial.Chebyshev.U ℝ (m-2)).eval x := by
    have h := congrArg (fun p : Polynomial ℝ => p.eval x) hpoly
    simpa using h
  have hT : |(Polynomial.Chebyshev.T ℝ m).eval x| ≤ 1 := by
    have h := abs_le.mp hx
    rw [← Real.cos_arccos h.1 h.2, Polynomial.Chebyshev.T_real_cos]
    exact Real.abs_cos_le_one _
  apply threshold_monotone _ _ k₁ k₂ ?_ hk₂ hk hk₁ active
  rw [← heval, abs_mul]
  norm_num
  linarith

end TwelveSeats.MomentThresholdCore
end

-- From MomentStrictGrid.lean
noncomputable section
namespace TwelveSeats.MomentStrictGrid

def chebyshevNumerator (m : ℕ) (κ x : ℝ) : ℝ :=
  (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval x -
    κ^2 * (Polynomial.Chebyshev.U ℝ ((m : ℤ)-2)).eval x

def gridAngle (m j : ℕ) : ℝ := Real.pi * j / m
def gridPoint (m j : ℕ) : ℝ := Real.cos (gridAngle m j)

theorem numerator_at_grid {m j : ℕ} (hm : 2 ≤ m) (hj : 1 ≤ j) (hjm : j < m)
    (κ : ℝ) :
    chebyshevNumerator m κ (gridPoint m j) =
      (-1:ℝ)^j * (1+κ^2) := by
  let θ := gridAngle m j
  have hmR : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hjR : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hjmR : (j:ℝ) < m := by exact_mod_cast hjm
  have hθ0 : 0 < θ := by
    dsimp [θ, gridAngle]
    exact div_pos (mul_pos Real.pi_pos hjR) hmR
  have hθπ : θ < Real.pi := by
    dsimp [θ, gridAngle]
    rw [div_lt_iff₀ hmR]
    exact mul_lt_mul_of_pos_left hjmR Real.pi_pos
  have hmθ : (m:ℝ)*θ = (j:ℝ)*Real.pi := by
    dsimp [θ, gridAngle]
    have hmne : (m:ℝ) ≠ 0 := ne_of_gt hmR
    field_simp
  have hplus : ((m+1:ℕ):ℝ)*θ = (j:ℝ)*Real.pi+θ := by
    calc
      ((m+1:ℕ):ℝ)*θ = ((m:ℝ)+1)*θ := by norm_num
      _ = (m:ℝ)*θ+θ := by ring
      _ = (j:ℝ)*Real.pi+θ := by rw [hmθ]
  have hminus : ((m:ℝ)-1)*θ = (j:ℝ)*Real.pi-θ := by
    calc
      ((m:ℝ)-1)*θ = (m:ℝ)*θ-θ := by ring
      _ = (j:ℝ)*Real.pi-θ := by rw [hmθ]
  have hsinPlus : Real.sin (((m+1:ℕ):ℝ)*θ) = (-1:ℝ)^j*Real.sin θ := by
    rw [hplus, add_comm, Real.sin_add_nat_mul_pi]
  have hsinMinus : Real.sin ((j:ℝ)*Real.pi-θ) =
      (-1:ℝ)^j * (-Real.sin θ) := by
    have heq : (j:ℝ)*Real.pi-θ = -θ+(j:ℝ)*Real.pi := by ring
    rw [heq, Real.sin_add_nat_mul_pi, Real.sin_neg]
  have hUm := Polynomial.Chebyshev.U_real_cos θ (m:ℤ)
  have hUmIndex : ((m:ℤ)+1:ℝ) = ((m+1:ℕ):ℝ) := by push_cast; ring
  rw [hUmIndex, hsinPlus] at hUm
  have hsne : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ)
  have hUmval : (Polynomial.Chebyshev.U ℝ (m:ℤ)).eval (Real.cos θ) = (-1:ℝ)^j :=
    mul_right_cancel₀ hsne hUm
  have hUm2 := Polynomial.Chebyshev.U_real_cos θ ((m:ℤ)-2)
  have hUm2Index : ((↑((m:ℤ)-2):ℝ)+1) = (m:ℝ)-1 := by push_cast; ring
  rw [hUm2Index, hminus, hsinMinus] at hUm2

  have hUm2val :
      (Polynomial.Chebyshev.U ℝ ((m:ℤ)-2)).eval (Real.cos θ) = -(-1:ℝ)^j := by
    have heq : ((-1:ℝ)^j * (-Real.sin θ)) = (-(-1:ℝ)^j) * Real.sin θ := by ring
    rw [heq] at hUm2
    exact mul_right_cancel₀ hsne hUm2
  change chebyshevNumerator m κ (Real.cos θ) = _
  rw [chebyshevNumerator, hUmval, hUm2val]
  ring

theorem numerator_at_one (m : ℕ) (κ : ℝ) :
    chebyshevNumerator m κ 1 = (m:ℝ)+1-κ^2*((m:ℝ)-1) := by
  rw [chebyshevNumerator, Polynomial.Chebyshev.U_eval_one,
    Polynomial.Chebyshev.U_eval_one]
  push_cast
  ring

theorem numerator_endpoint_above_threshold {m : ℕ} (hm : 2 ≤ m)
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ < 1) :
    2*κ < |chebyshevNumerator m κ 1| := by
  rw [numerator_at_one]
  have hm' : (1:ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have hf : (m:ℝ)+1-κ^2*((m:ℝ)-1)-2*κ =
      (1-κ)*(((m:ℝ)-1)*κ+((m:ℝ)+1)) := by ring
  have hfirst : 0 < 1-κ := sub_pos.mpr hκ1
  have hsecond : 0 < ((m:ℝ)-1)*κ+((m:ℝ)+1) := by positivity
  have hpos : 2*κ < (m:ℝ)+1-κ^2*((m:ℝ)-1) := by
    have hprod := mul_pos hfirst hsecond
    linarith [hf]

  rw [abs_of_pos (by linarith)]
  exact hpos

theorem gridPoint_succ_lt {m j : ℕ} (hm : 0 < m) (hjm : j < m) :
    gridPoint m (j+1) < gridPoint m j := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hjn : j+1 ≤ m := by omega
  have hangle : gridAngle m j < gridAngle m (j+1) := by
    unfold gridAngle
    rw [div_lt_div_iff_of_pos_right hmR]
    exact mul_lt_mul_of_pos_left
      (by exact_mod_cast (Nat.lt_succ_self j)) Real.pi_pos
  have hangle0 : 0 ≤ gridAngle m j := by unfold gridAngle; positivity
  have hangle1pi : gridAngle m (j+1) ≤ Real.pi := by
    unfold gridAngle
    rw [div_le_iff₀ hmR]
    have hjn' : ((j+1:ℕ):ℝ) ≤ m := by exact_mod_cast hjn
    exact mul_le_mul_of_nonneg_left hjn' Real.pi_pos.le
  exact Real.cos_lt_cos_of_nonneg_of_le_pi hangle0 hangle1pi hangle

private theorem numerator_one_pos {m : ℕ} (hm : 2 ≤ m) (κ : ℝ)
    (hκ : 0 ≤ κ) (hκ1 : κ < 1) :
    0 < chebyshevNumerator m κ 1 := by
  rw [numerator_at_one]
  have hsq : κ^2 < 1 := by
    have hprod := mul_pos (sub_pos.mpr hκ1) (by linarith : 0 < 1+κ)
    nlinarith
  have hmpos : 0 < (m:ℝ)-1 := by
    have hmn : 1 < m := by omega
    have hmnR : (1:ℝ) < (m:ℝ) := by exact_mod_cast hmn
    linarith
  have hfactor : (m:ℝ)+1-κ^2*((m:ℝ)-1)-2 =
      ((m:ℝ)-1)*(1-κ^2) := by ring
  have hprod := mul_pos hmpos (sub_pos.mpr hsq)
  have hp2 : 2 < (m:ℝ)+1-κ^2*((m:ℝ)-1) := by
    linarith [hfactor, hprod]
  linarith

/-- The positive threshold is reached between the first two cosine mesh points. -/
theorem exists_first_threshold_root {m : ℕ} (hm : 2 ≤ m)
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ < 1) :
    ∃ x ∈ Set.Ioo (gridPoint m 1) (gridPoint m 0),
      chebyshevNumerator m κ x = 2*κ := by
  have horder : gridPoint m 1 < gridPoint m 0 := by
    simpa using gridPoint_succ_lt (m := m) (j := 0) (by omega) (by omega)
  have hzero : gridPoint m 0 = 1 := by simp [gridPoint, gridAngle]
  have hleft : chebyshevNumerator m κ (gridPoint m 1) < 2*κ := by
    rw [numerator_at_grid hm (j := 1) (by omega) (by omega)]
    norm_num
    nlinarith [sq_nonneg κ]
  have hright : 2*κ < chebyshevNumerator m κ (gridPoint m 0) := by
    rw [hzero]
    have h := numerator_endpoint_above_threshold hm κ hκ hκ1
    rw [abs_of_pos (numerator_one_pos hm κ hκ hκ1)] at h
    exact h
  have hcont : Continuous (chebyshevNumerator m κ) := by
    unfold chebyshevNumerator
    fun_prop
  have hmem : 2*κ ∈ Set.Icc
      (chebyshevNumerator m κ (gridPoint m 1))
      (chebyshevNumerator m κ (gridPoint m 0)) := ⟨hleft.le, hright.le⟩
  obtain ⟨x, hx, hfx⟩ :=
    (intermediate_value_Icc horder.le hcont.continuousOn) hmem
  have hnotleft : x ≠ gridPoint m 1 := by
    intro heq
    rw [heq] at hfx
    linarith
  have hnotright : x ≠ gridPoint m 0 := by
    intro heq
    rw [heq] at hfx
    linarith
  exact ⟨x, ⟨lt_of_le_of_ne hx.1 hnotleft.symm,
    lt_of_le_of_ne hx.2 hnotright⟩, hfx⟩

end TwelveSeats.MomentStrictGrid
end

-- From MomentStrictSupport.lean
/-! Strict threshold expansion at a boundary point. This is a statement about
the threshold sets, not a proof that the density satisfies moment constraints. -/
noncomputable section
namespace TwelveSeats.MomentStrictSupport
open TwelveSeats.MomentStrictGrid

theorem strict_at_boundary (a b k₁ k₂ : ℝ) (hab : |a-b| ≤ 2)
    (hk₂ : 0 ≤ k₂) (hk : k₂ < k₁) (hk₁ : k₁ < 1)
    (hboundary : |a-k₁^2*b| = 2*k₁) :
    2*k₂ < |a-k₂^2*b| := by
  have hk₁0 : 0 < k₁ := by linarith
  have hbound : (a-b)^2 - 4 ≤ 0 := by
    have hmul : 0 ≤ (2-|a-b|)*(2+|a-b|) :=
      mul_nonneg (by linarith) (by have := abs_nonneg (a-b); linarith)
    have heq : |a-b|^2 = (a-b)^2 := sq_abs (a-b)
    nlinarith
  have hq₁ : (a-k₁^2*b)^2 - 4*k₁^2 = 0 := by
    have heq : |a-k₁^2*b|^2 = (a-k₁^2*b)^2 := sq_abs _
    nlinarith [hboundary]
  have hdiff : 0 < k₁^2-k₂^2 := by nlinarith
  have hone₁ : 0 < 1-k₁^2 := by nlinarith
  have hone₂ : 0 < 1-k₂^2 := by nlinarith
  have hq₂ : 0 < (a-k₂^2*b)^2-4*k₂^2 := by
    by_contra hn
    have hnon : (a-k₂^2*b)^2-4*k₂^2 ≤ 0 := by linarith
    have hfirst : (1-k₁^2)*((a-k₂^2*b)^2-4*k₂^2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hone₁.le hnon
    have hsecond : (k₁^2-k₂^2)*((a-b)^2-4) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hdiff.le hbound
    have hcoef : 0 < (1-k₂^2)*(k₁^2-k₂^2)*(1-k₁^2) :=
      mul_pos (mul_pos hone₂ hdiff) hone₁
    have hthird : 0 ≤ b^2*((1-k₂^2)*(k₁^2-k₂^2)*(1-k₁^2)) :=
      mul_nonneg (sq_nonneg b) hcoef.le
    have ident :
        (1-k₂^2)*((a-k₁^2*b)^2-4*k₁^2) =
        (1-k₁^2)*((a-k₂^2*b)^2-4*k₂^2) +
        (k₁^2-k₂^2)*((a-b)^2-4) -
        b^2*((1-k₂^2)*(k₁^2-k₂^2)*(1-k₁^2)) := by ring
    have hzero : b^2*((1-k₂^2)*(k₁^2-k₂^2)*(1-k₁^2)) = 0 := by
      nlinarith [ident]
    have hb : b = 0 := by
      by_contra hb
      have hpos := mul_pos (sq_pos_of_ne_zero hb) hcoef
      linarith
    subst b
    simp only [mul_zero, sub_zero] at hq₁ hnon
    nlinarith
  by_contra hn
  have habs : |a-k₂^2*b| ≤ 2*k₂ := by linarith
  have hprod : 0 ≤ (2*k₂-|a-k₂^2*b|)*(2*k₂+|a-k₂^2*b|) :=
    mul_nonneg (by linarith) (by have := abs_nonneg (a-k₂^2*b); linarith)
  have heq : |a-k₂^2*b|^2 = (a-k₂^2*b)^2 := sq_abs _
  nlinarith

/-- The strict threshold support for one moment order. -/
def Active (m : ℕ) (κ : ℝ) : Set ℝ :=
  {x | x ∈ Set.Icc (-1:ℝ) 1 ∧
    2*κ < |(Polynomial.Chebyshev.U ℝ (m : ℤ)).eval x -
      κ^2*(Polynomial.Chebyshev.U ℝ ((m : ℤ)-2)).eval x|}

theorem active_strictly_increases {m : ℕ} (hm : 2 ≤ m) {k₁ k₂ : ℝ}
    (hk₂ : 0 ≤ k₂) (hk : k₂ < k₁) (hk₁ : k₁ < 1) :
    Active m k₁ ⊂ Active m k₂ := by
  have hk₁0 : 0 ≤ k₁ := by linarith
  have hsub : Active m k₁ ⊆ Active m k₂ := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    have hxabs : |x| ≤ 1 := abs_le.mpr hx.1
    exact TwelveSeats.MomentThresholdCore.chebyshev_support_nesting
      (m : ℤ) x k₁ k₂ hxabs hk₂ hk.le hk₁.le hx.2
  obtain ⟨x, hxmesh, hxroot⟩ := exists_first_threshold_root hm k₁ hk₁0 hk₁
  have hxlo : -1 < x := by
    have hcos := Real.neg_one_le_cos (gridAngle m 1)
    exact lt_of_le_of_lt hcos hxmesh.1
  have hxhi : x < 1 := by
    have hzero : gridPoint m 0 = 1 := by simp [gridPoint, gridAngle]
    simpa [hzero] using hxmesh.2
  have hxabs : |x| ≤ 1 := abs_le.mpr ⟨hxlo.le, hxhi.le⟩
  have hpoly : 2 * Polynomial.Chebyshev.T ℝ (m : ℤ) =
      Polynomial.Chebyshev.U ℝ (m : ℤ) -
        Polynomial.Chebyshev.U ℝ ((m : ℤ)-2) := by
    simpa using Polynomial.Chebyshev.two_mul_T_eq_U_sub_U ℝ ((m : ℤ)-2)
  have heval : 2*(Polynomial.Chebyshev.T ℝ (m : ℤ)).eval x =
      (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval x -
        (Polynomial.Chebyshev.U ℝ ((m : ℤ)-2)).eval x := by
    have h := congrArg (fun p : Polynomial ℝ => p.eval x) hpoly
    simpa using h
  have hT : |(Polynomial.Chebyshev.T ℝ (m : ℤ)).eval x| ≤ 1 := by
    rw [← Real.cos_arccos hxlo.le hxhi.le, Polynomial.Chebyshev.T_real_cos]
    exact Real.abs_cos_le_one _
  have hab : |(Polynomial.Chebyshev.U ℝ (m : ℤ)).eval x -
      (Polynomial.Chebyshev.U ℝ ((m : ℤ)-2)).eval x| ≤ 2 := by
    rw [← heval, abs_mul]
    norm_num
    linarith
  have hboundary :
      |(Polynomial.Chebyshev.U ℝ (m : ℤ)).eval x -
        k₁^2*(Polynomial.Chebyshev.U ℝ ((m : ℤ)-2)).eval x| = 2*k₁ := by
    change |chebyshevNumerator m k₁ x| = 2*k₁
    rw [hxroot, abs_of_nonneg (by linarith)]
  have hxnew : x ∈ Active m k₂ := by
    refine ⟨⟨hxlo.le, hxhi.le⟩, ?_⟩
    exact strict_at_boundary _ _ k₁ k₂ hab hk₂ hk hk₁ hboundary
  have hxold : x ∉ Active m k₁ := by
    intro hx
    exact (lt_irrefl (2*k₁)) (hboundary ▸ hx.2)
  apply Set.ssubset_iff_subset_ne.mpr
  refine ⟨hsub, ?_⟩
  intro heq
  exact hxold (heq.symm ▸ hxnew)

/-- Strict expansion also covers order one and the zero-budget endpoint. -/
theorem active_strictly_increases_all {m : ℕ} (hm : 1 ≤ m) {k₁ k₂ : ℝ}
    (hk₂ : 0 ≤ k₂) (hk : k₂ < k₁) (hk₁ : k₁ ≤ 1) :
    Active m k₁ ⊂ Active m k₂ := by
  have hk₁0 : 0 ≤ k₁ := by linarith
  have hsub : Active m k₁ ⊆ Active m k₂ := by
    intro x hx
    exact ⟨hx.1, TwelveSeats.MomentThresholdCore.chebyshev_support_nesting
      (m : ℤ) x k₁ k₂ (abs_le.mpr hx.1) hk₂ hk.le hk₁ hx.2⟩
  by_cases hmone : m = 1
  · subst m
    have hxnew : k₁ ∈ Active 1 k₂ := by
      refine ⟨⟨by linarith, hk₁⟩, ?_⟩
      simp only [Int.reduceSub, Nat.cast_one,
        Polynomial.Chebyshev.U_one, Polynomial.Chebyshev.U_neg_one,
        Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, Polynomial.eval_zero, mul_zero, sub_zero]
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hxold : k₁ ∉ Active 1 k₁ := by
      rintro ⟨_, h⟩
      simp only [Int.reduceSub, Nat.cast_one,
        Polynomial.Chebyshev.U_one, Polynomial.Chebyshev.U_neg_one,
        Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, Polynomial.eval_zero, mul_zero, sub_zero] at h
      rw [abs_of_nonneg (by linarith)] at h
      linarith
    refine Set.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
    intro heq
    exact hxold (heq.symm ▸ hxnew)
  · have hm' : 2 ≤ m := by omega
    by_cases hlt : k₁ < 1
    · exact active_strictly_increases hm' hk₂ hk hlt
    · have heq : k₁ = 1 := by linarith
      subst k₁
      have hxnew : (1:ℝ) ∈ Active m k₂ := by
        refine ⟨by norm_num, ?_⟩
        change 2*k₂ < |chebyshevNumerator m k₂ 1|
        exact numerator_endpoint_above_threshold hm' k₂ hk₂ hk
      have hxold : (1:ℝ) ∉ Active m 1 := by
        rintro ⟨_, h⟩
        change 2*(1:ℝ) < |chebyshevNumerator m 1 1| at h
        rw [numerator_at_one] at h
        norm_num at h
      refine Set.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
      intro hsame
      exact hxold (hsame.symm ▸ hxnew)

end TwelveSeats.MomentStrictSupport
end

theorem solution : (∀ (m : ℤ) (k₁ k₂ : ℝ),
    0 ≤ k₂ → k₂ ≤ k₁ → k₁ ≤ 1 →
    MomentThreshold.active m k₁ ⊆ MomentThreshold.active m k₂) ∧
  (∀ (m : ℕ) (k₁ k₂ : ℝ), 1 ≤ m →
    0 ≤ k₂ → k₂ < k₁ → k₁ ≤ 1 →
    MomentThreshold.active (m : ℤ) k₁ ⊂ MomentThreshold.active (m : ℤ) k₂) := by
  constructor
  · intro m k₁ k₂ hk₂ hk hk₁ x hx
    exact ⟨hx.1, TwelveSeats.MomentThresholdCore.chebyshev_support_nesting
      m x k₁ k₂ hx.1 hk₂ hk hk₁ hx.2⟩
  · intro m k₁ k₂ hm hk₂ hk hk₁
    have heq (k : ℝ) : MomentThreshold.active (m : ℤ) k =
        TwelveSeats.MomentStrictSupport.Active m k := by
      ext x
      simp [MomentThreshold.active, TwelveSeats.MomentStrictSupport.Active, abs_le]
    rw [heq, heq]
    exact TwelveSeats.MomentStrictSupport.active_strictly_increases_all hm hk₂ hk hk₁

#print axioms solution

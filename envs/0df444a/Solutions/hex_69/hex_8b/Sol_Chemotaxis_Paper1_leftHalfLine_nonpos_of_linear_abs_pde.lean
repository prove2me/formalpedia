-- Prove2me | solution 1 for Chemotaxis.Paper1.leftHalfLine_nonpos_of_linear_abs_pde
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:54:19.750856+00:00
-- url     : https://prove2.me/submissions/ee360c43-fced-4d4b-bc0c-e89535c11b0d

import Mathlib
import Theorems.hex_83.hex_4e.Thm_Chemotaxis_Paper1_exists_leftHalfLineSlab_approx_max_deriv_data

set_option maxSynthPendingDepth 3

section
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
theorem leftHalfLineSlabValues_nonempty
    {T z₀ : ℝ} (hT : 0 ≤ T) (u : ℝ → ℝ → ℝ) :
    (leftHalfLineSlabValues T z₀ u).Nonempty := by
  exact ⟨u 0 z₀, 0, ⟨le_rfl, hT⟩, z₀,
    Set.mem_Iic.mpr le_rfl, rfl⟩
theorem leftHalfLineSlabValues_bddAbove
    {T z₀ A : ℝ} {u : ℝ → ℝ → ℝ}
    (hupper : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Set.Iic z₀,
      u t x ≤ A) :
    BddAbove (leftHalfLineSlabValues T z₀ u) := by
  refine ⟨A, ?_⟩
  rintro a ⟨t, ht, x, hx, rfl⟩
  exact hupper t ht x hx
theorem le_leftHalfLineSlabSup
    {T z₀ A : ℝ} {u : ℝ → ℝ → ℝ}
    (_hT : 0 ≤ T)
    (hupper : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Set.Iic z₀,
      u t x ≤ A)
    {t x : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (hx : x ∈ Set.Iic z₀) :
    u t x ≤ leftHalfLineSlabSup T z₀ u := by
  exact le_csSup (leftHalfLineSlabValues_bddAbove hupper)
    ⟨t, ht, x, hx, rfl⟩
theorem leftHalfLineSlabSup_le
    {T z₀ A : ℝ} {u : ℝ → ℝ → ℝ}
    (hT : 0 ≤ T)
    (hupper : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Set.Iic z₀,
      u t x ≤ A) :
    leftHalfLineSlabSup T z₀ u ≤ A := by
  exact csSup_le (leftHalfLineSlabValues_nonempty hT u) (by
    rintro a ⟨t, ht, x, hx, rfl⟩
    exact hupper t ht x hx)
/-- Scalar parabolic closure on a left half-line.  The initial and right
boundary ceilings are both `C`; a strict negative reaction at any larger
slab supremum prevents crossing. -/
theorem leftHalfLineSlabSup_le_of_scalar_pde
    {T z₀ C A K : ℝ} {u : ℝ → ℝ → ℝ} {G : ℝ → ℝ}
    (hT : 0 < T) (hK : 0 ≤ K)
    (hcont : Continuous (fun q : ℝ × ℝ => u q.1 q.2))
    (hupper : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Set.Iic z₀,
      u t x ≤ A)
    (hinit : ∀ x ∈ Set.Iic z₀, u 0 x ≤ C)
    (hboundary : ∀ t ∈ Set.Icc (0 : ℝ) T, u t z₀ ≤ C)
    (hGcont : Continuous G)
    (hGstrict : C < leftHalfLineSlabSup T z₀ u →
      G (leftHalfLineSlabSup T z₀ u) < 0)
    (htime : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun s : ℝ => u s x)
        (deriv (fun s : ℝ => u s x) t) t)
    (hspace1 : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => u t y)
        (deriv (fun y : ℝ => u t y) x) x)
    (hspace2 : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => deriv (fun z : ℝ => u t z) y)
        (deriv (fun y : ℝ => deriv (fun z : ℝ => u t z) y) x) x)
    (hpde : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T → x < z₀ →
      deriv (fun s : ℝ => u s x) t ≤
        deriv (fun y : ℝ => deriv (fun z : ℝ => u t z) y) x +
          K * |deriv (fun y : ℝ => u t y) x| + G (u t x)) :
    leftHalfLineSlabSup T z₀ u ≤ C := by
  let L : ℝ := leftHalfLineSlabSup T z₀ u
  have hLA : L ≤ A := leftHalfLineSlabSup_le hT.le hupper
  by_contra hnot
  have hCL : C < L := lt_of_not_ge hnot
  have hGL : G L < 0 := by
    simpa [L] using hGstrict (by simpa [L] using hCL)
  have hGat : ContinuousAt G L := hGcont.continuousAt
  rw [Metric.continuousAt_iff] at hGat
  obtain ⟨d, hd, hGclose⟩ := hGat (-G L / 2) (by linarith)
  let delta : ℝ := min ((L - C) / 4) (d / 4)
  have hdelta : 0 < delta := by
    dsimp [delta]
    exact lt_min (div_pos (sub_pos.mpr hCL) (by norm_num))
      (div_pos hd (by norm_num))
  have hgap : C + 2 * delta < L := by
    have hle : delta ≤ (L - C) / 4 := by
      dsimp [delta]
      exact min_le_left _ _
    linarith
  let rho : ℝ := (-G L) / (4 * (K + 1))
  have hKone : 0 < K + 1 := by linarith
  have hrho : 0 < rho := by
    dsimp [rho]
    exact div_pos (neg_pos.mpr hGL) (mul_pos (by norm_num) hKone)
  obtain ⟨t, ht, x, hx, huclose, hut, hux, huxx⟩ :=
    exists_leftHalfLineSlab_approx_max_deriv_data hT hdelta hrho
      hcont hupper hinit hboundary hgap htime hspace1 hspace2
  have huL : u t x ≤ L :=
    le_leftHalfLineSlabSup hT.le hupper ⟨ht.1.le, ht.2⟩
      (Set.mem_Iic.mpr hx.le)
  have hudist : dist (u t x) L < d := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr huL)]
    have hdeltaD : 2 * delta < d := by
      have hle : delta ≤ d / 4 := by
        dsimp [delta]
        exact min_le_right _ _
      linarith
    linarith
  have hGnear := hGclose hudist
  rw [Real.dist_eq] at hGnear
  have hGu : G (u t x) < G L / 2 := by
    have h := lt_of_le_of_lt (le_abs_self (G (u t x) - G L)) hGnear
    linarith
  have hpdeAt := hpde (t := t) (x := x) ht hx
  have hrhoId : (K + 1) * rho = -G L / 4 := by
    dsimp [rho]
    field_simp [ne_of_gt hKone]
  have hRhsNeg :
      deriv (fun y : ℝ => deriv (fun z : ℝ => u t z) y) x +
          K * |deriv (fun y : ℝ => u t y) x| + G (u t x) < 0 := by
    have hKux : K * |deriv (fun y : ℝ => u t y) x| ≤ K * rho :=
      mul_le_mul_of_nonneg_left hux.le hK
    calc
      deriv (fun y : ℝ => deriv (fun z : ℝ => u t z) y) x +
            K * |deriv (fun y : ℝ => u t y) x| + G (u t x)
          < rho + K * rho + G L / 2 := by linarith
      _ = (K + 1) * rho + G L / 2 := by ring
      _ = G L / 4 := by rw [hrhoId]; ring
      _ < 0 := by linarith
  linarith
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter Topology Set Real
open Chemotaxis

theorem solution
    {T x₀ A K L : ℝ} {d : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hA : 0 ≤ A) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hcont : Continuous (fun z : ℝ × ℝ => d z.1 z.2))
    (hupper : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Set.Iic x₀, d t x ≤ A)
    (hinit : ∀ x ∈ Set.Iic x₀, d 0 x ≤ 0)
    (hboundary : ∀ t ∈ Set.Icc (0 : ℝ) T, d t x₀ ≤ 0)
    (htime : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun s : ℝ => d s x)
        (deriv (fun s : ℝ => d s x) t) t)
    (hspace1 : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => d t y)
        (deriv (fun y : ℝ => d t y) x) x)
    (hspace2 : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => deriv (fun z : ℝ => d t z) y)
        (deriv (fun y : ℝ => deriv (fun z : ℝ => d t z) y) x) x)
    (hpde : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T → x < x₀ →
      deriv (fun s : ℝ => d s x) t ≤
        deriv (fun y : ℝ => deriv (fun z : ℝ => d t z) y) x +
          K * |deriv (fun y : ℝ => d t y) x| + L * |d t x|) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Set.Iic x₀, d t x ≤ 0 := by
  let D : ℝ := L + 1
  let E : ℝ → ℝ := fun t => Real.exp (-(D * t))
  let r : ℝ → ℝ → ℝ := fun t x => E t * d t x
  let F : ℝ → ℝ := fun s => L * |s| - D * s
  have hD : 0 < D := by dsimp [D]; linarith
  have hE0 : ∀ t, 0 < E t := fun t => Real.exp_pos _
  have hEone : ∀ t ∈ Set.Icc (0 : ℝ) T, E t ≤ 1 := by
    intro t ht
    dsimp [E]
    simpa using Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hD.le ht.1))
  have hcontr : Continuous (fun z : ℝ × ℝ => r z.1 z.2) := by
    have hEcont : Continuous E := by
      dsimp [E]
      fun_prop
    exact (hEcont.comp continuous_fst).mul hcont
  have hupperr : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Set.Iic x₀,
      r t x ≤ A := by
    intro t ht x hx
    calc
      r t x = E t * d t x := rfl
      _ ≤ E t * A := mul_le_mul_of_nonneg_left (hupper t ht x hx) (hE0 t).le
      _ ≤ 1 * A := mul_le_mul_of_nonneg_right (hEone t ht) hA
      _ = A := one_mul _
  have hinitr : ∀ x ∈ Set.Iic x₀, r 0 x ≤ 0 := by
    intro x hx
    simpa [r, E] using hinit x hx
  have hboundaryr : ∀ t ∈ Set.Icc (0 : ℝ) T, r t x₀ ≤ 0 := by
    intro t ht
    exact mul_nonpos_of_nonneg_of_nonpos (hE0 t).le (hboundary t ht)
  have hEderiv : ∀ t, HasDerivAt E (-D * E t) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ => -(D * s)) (-D) t := by
      have hsimpa := ((hasDerivAt_id t).const_mul D).neg; simp only [id_eq, mul_one] at hsimpa ⊢;
      exact hsimpa
    simpa [E, mul_comm] using hlin.exp
  have htimer : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun s : ℝ => r s x)
        (deriv (fun s : ℝ => r s x) t) t := by
    intro t x ht
    have hraw := (hEderiv t).mul (htime (t := t) (x := x) ht)
    exact hraw.differentiableAt.hasDerivAt
  have hspace1r : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => r t y)
        (deriv (fun y : ℝ => r t y) x) x := by
    intro t x ht
    have hraw := (hspace1 (t := t) (x := x) ht).const_mul (E t)
    simpa [r] using hraw.differentiableAt.hasDerivAt
  have hderivr : ∀ ⦃t : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T → ∀ y,
      deriv (fun z : ℝ => r t z) y =
        E t * deriv (fun z : ℝ => d t z) y := by
    intro t ht y
    have hraw := (hspace1 (t := t) (x := y) ht).const_mul (E t)
    exact hraw.deriv
  have hspace2r : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => deriv (fun z : ℝ => r t z) y)
        (deriv (fun y : ℝ => deriv (fun z : ℝ => r t z) y) x) x := by
    intro t x ht
    have hfun : (fun y : ℝ => deriv (fun z : ℝ => r t z) y) =
        fun y => E t * deriv (fun z : ℝ => d t z) y := by
      funext y
      exact hderivr ht y
    rw [hfun]
    exact ((hspace2 (t := t) (x := x) ht).const_mul
      (E t)).differentiableAt.hasDerivAt
  have hFcont : Continuous F := by
    dsimp [F]
    fun_prop
  have hFstrict : 0 < leftHalfLineSlabSup T x₀ r →
      F (leftHalfLineSlabSup T x₀ r) < 0 := by
    intro hsup
    dsimp [F, D]
    rw [abs_of_pos hsup]
    linarith
  have hpder : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T → x < x₀ →
      deriv (fun s : ℝ => r s x) t ≤
        deriv (fun y : ℝ => deriv (fun z : ℝ => r t z) y) x +
          K * |deriv (fun y : ℝ => r t y) x| + F (r t x) := by
    intro t x ht hx
    have hEt0 : 0 < E t := hE0 t
    have hrt : deriv (fun s : ℝ => r s x) t =
        -D * r t x + E t * deriv (fun s : ℝ => d s x) t := by
      have hraw := (hEderiv t).mul (htime (t := t) (x := x) ht)
      convert hraw.deriv using 1 <;> (try rfl)
      dsimp [r]
      ring
    have hrx : deriv (fun y : ℝ => r t y) x =
        E t * deriv (fun y : ℝ => d t y) x := hderivr ht x
    have hrxabs : |deriv (fun y : ℝ => r t y) x| =
        E t * |deriv (fun y : ℝ => d t y) x| := by
      rw [hrx, abs_mul, abs_of_pos hEt0]
    have hfun : (fun y : ℝ => deriv (fun z : ℝ => r t z) y) =
        fun y => E t * deriv (fun z : ℝ => d t z) y := by
      funext y
      exact hderivr ht y
    have hrxx : deriv (fun y : ℝ => deriv (fun z : ℝ => r t z) y) x =
        E t * deriv (fun y : ℝ => deriv (fun z : ℝ => d t z) y) x := by
      rw [hfun]
      exact ((hspace2 (t := t) (x := x) ht).const_mul (E t)).deriv
    have hrabs : |r t x| = E t * |d t x| := by
      rw [show r t x = E t * d t x from rfl, abs_mul, abs_of_pos hEt0]
    have hscaled := mul_le_mul_of_nonneg_left (hpde ht hx) hEt0.le
    rw [hrt, hrxx, hrxabs]
    dsimp [F]
    rw [hrabs]
    nlinarith
  have hrsup : leftHalfLineSlabSup T x₀ r ≤ 0 :=
    leftHalfLineSlabSup_le_of_scalar_pde hT hK hcontr hupperr hinitr
      hboundaryr hFcont hFstrict htimer hspace1r hspace2r hpder
  intro t ht x hx
  have hrle : r t x ≤ leftHalfLineSlabSup T x₀ r :=
    le_leftHalfLineSlabSup hT.le hupperr ht hx
  have hr0 : r t x ≤ 0 := hrle.trans hrsup
  dsimp [r] at hr0
  exact nonpos_of_mul_nonpos_left (by simpa [mul_comm] using hr0) (hE0 t)

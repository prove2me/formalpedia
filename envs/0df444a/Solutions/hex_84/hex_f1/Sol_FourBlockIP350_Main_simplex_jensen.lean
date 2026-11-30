-- Prove2me | solution 1 for FourBlockIP350.Main.simplex_jensen
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:03:58.616341+00:00
-- url     : https://prove2.me/submissions/8a7b3d7b-d108-4dea-9849-efbc67a85fd0

import Mathlib
import Definitions.hex_0c.hex_04.Def_FourBlockIP350_Main_LatticeConvexity
import Theorems.hex_cc.hex_4b.Thm_FourBlockIP350_Main_simplex_midpoints

open scoped BigOperators

namespace FourBlockIP350.Main.LAT1

open FourBlockIP350.Main

theorem realVec_add {k : ℕ} (a b : ZVec k) : realVec (a + b) = realVec a + realVec b := by
  funext j; simp [realVec]

theorem realVec_sub {k : ℕ} (a b : ZVec k) : realVec (a - b) = realVec a - realVec b := by
  funext j; simp [realVec]

theorem realVec_smul {k : ℕ} (c : ℤ) (a : ZVec k) : realVec (c • a) = (c : ℝ) • realVec a := by
  funext j; simp [realVec]

theorem realVec_sum {k m : ℕ} (a : Fin m → ℕ) (p : Fin m → ZVec k) :
    realVec (∑ i, (a i : ℤ) • p i) = ∑ i, (a i : ℝ) • realVec (p i) := by
  funext j; simp [realVec, Finset.sum_apply]

theorem realVec_inj {k : ℕ} {a b : ZVec k} (h : realVec a = realVec b) : a = b := by
  funext j; have := congrFun h j; simp [realVec] at this; exact this

theorem mem_hull_iff {E : Type} [AddCommGroup E] [Module ℝ E] {m : ℕ} (v : Fin m → E) (z : E) :
    z ∈ convexHull ℝ (Set.range v) ↔
      ∃ μ : Fin m → ℝ, (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1 ∧ ∑ i, μ i • v i = z := by
  classical
  constructor
  · intro hz
    rw [convexHull_range_eq_exists_affineCombination] at hz
    obtain ⟨s, w, hw0, hw1, rfl⟩ := hz
    refine ⟨fun i => if i ∈ s then w i else 0, ?_, ?_, ?_⟩
    · intro i; dsimp only; split_ifs with h
      · exact hw0 i h
      · exact le_refl _
    · rw [Finset.sum_ite_mem, Finset.univ_inter]; exact hw1
    · rw [Finset.affineCombination_eq_linear_combination s v w hw1]
      simp only [ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
  · rintro ⟨μ, h0, h1, rfl⟩
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => h0 i) h1
      (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)

theorem coeff_unique {k r : ℕ} {p : Fin (r+1) → ZVec k} (hp : IndependentPoints p)
    (a b : Fin (r+1) → ℝ) (hs : ∑ i, a i = ∑ i, b i)
    (hv : ∑ i, a i • realVec (p i) = ∑ i, b i • realVec (p i)) : a = b := by
  have h := hp (a - b) (by simp [Finset.sum_sub_distrib, hs])
    (by simp [sub_smul, Finset.sum_sub_distrib, hv])
  funext i; have := h i; simp at this; linarith

theorem dilated_coeffs {k r : ℕ} (hk : 0 < k) {p : Fin (r+1) → ZVec k} {z : RVec k}
    (hz : z ∈ DilatedSimplex p) :
    ∃ β : Fin (r+1) → ℝ, (∀ i, 0 ≤ β i) ∧ ∑ i, β i = k ∧ ∑ i, β i • realVec (p i) = z := by
  obtain ⟨μ, h0, h1, hz⟩ := (mem_hull_iff _ _).1 hz
  refine ⟨fun i => (k : ℝ) * μ i, fun i => by have := h0 i; positivity, ?_, ?_⟩
  · rw [← Finset.mul_sum, h1, mul_one]
  · rw [← hz]; refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [realVec_smul, smul_smul]; push_cast; ring_nf

theorem mem_dilated {k r : ℕ} (hk : 0 < k) {p : Fin (r+1) → ZVec k} (γ : Fin (r+1) → ℝ)
    (h0 : ∀ i, 0 ≤ γ i) (hs : ∑ i, γ i = k) (z : RVec k)
    (hz : ∑ i, γ i • realVec (p i) = z) : z ∈ DilatedSimplex p := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  refine (mem_hull_iff _ _).2 ⟨fun i => γ i / k, fun i => div_nonneg (h0 i) (by positivity), ?_, ?_⟩
  · rw [← Finset.sum_div, hs, div_self hk']
  · rw [← hz]; refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [realVec_smul, smul_smul]; congr 1; push_cast; field_simp


theorem realVec_dil {k : ℕ} (a : ZVec k) : realVec ((k : ℤ) • a) = (k : ℝ) • realVec a := by
  rw [realVec_smul]; norm_cast

theorem affc_unique {k r : ℕ} (hk : 0 < k) {p : Fin (r+1) → ZVec k} (hp : IndependentPoints p)
    {z : RVec k} {a b : Fin (r+1) → ℝ} (ha : AffineCoordinates p z a)
    (hb : AffineCoordinates p z b) : a = b := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hc := coeff_unique hp (fun i => (k : ℝ) * a i) (fun i => (k : ℝ) * b i)
    (by rw [← Finset.mul_sum, ← Finset.mul_sum, ha.1, hb.1])
    (by
      have h1 := ha.2; have h2 := hb.2
      simp only [realVec_dil, smul_smul] at h1 h2
      simp only [mul_comm (k : ℝ)]; rw [h1, h2])
  funext i; have := congrFun hc i
  exact mul_left_cancel₀ hk' this

theorem coords_eq {k r : ℕ} (hk : 0 < k) {p : Fin (r+1) → ZVec k} (hp : IndependentPoints p)
    {z : RVec k} {a : Fin (r+1) → ℝ} (ha : AffineCoordinates p z a) :
    simplexCoordinates p z = a := by
  classical
  have hex : ∃ lam, AffineCoordinates p z lam := ⟨a, ha⟩
  unfold simplexCoordinates
  rw [dif_pos hex]
  exact affc_unique hk hp (Classical.choose_spec hex) ha

theorem affc_of_mem {k r : ℕ} {p : Fin (r+1) → ZVec k} {z : RVec k}
    (hz : z ∈ DilatedSimplex p) : ∃ a, AffineCoordinates p z a := by
  obtain ⟨μ, -, h1, h2⟩ := (mem_hull_iff _ _).1 hz
  exact ⟨μ, h1, h2⟩

theorem interp_vertex {k r : ℕ} (hk : 0 < k) {p : Fin (r+1) → ZVec k} (hp : IndependentPoints p)
    (h : ZVec k → ℝ) (i : Fin (r+1)) :
    simplexInterpolant h p (realVec ((k : ℤ) • p i)) = h ((k : ℤ) • p i) := by
  classical
  have ha : AffineCoordinates p (realVec ((k : ℤ) • p i)) (Pi.single i 1) := by
    constructor
    · simp
    · simp [Pi.single_apply]
  unfold simplexInterpolant
  rw [coords_eq hk hp ha]
  simp [Pi.single_apply]

theorem interp_mid {k r : ℕ} (hk : 0 < k) {p : Fin (r+1) → ZVec k} (hp : IndependentPoints p)
    (h : ZVec k → ℝ) {u v w : ZVec k} (hu : realVec u ∈ DilatedSimplex p)
    (hv : realVec v ∈ DilatedSimplex p) (huv : u + v = (2 : ℤ) • w) :
    2 * simplexInterpolant h p (realVec w) =
      simplexInterpolant h p (realVec u) + simplexInterpolant h p (realVec v) := by
  obtain ⟨a, ha⟩ := affc_of_mem hu
  obtain ⟨b, hb⟩ := affc_of_mem hv
  have hw : AffineCoordinates p (realVec w) (fun i => (a i + b i) / 2) := by
    constructor
    · rw [← Finset.sum_div, Finset.sum_add_distrib, ha.1, hb.1]; norm_num
    · have e : realVec w = (1/2 : ℝ) • (realVec u + realVec v) := by
        rw [← realVec_add, huv, realVec_smul]; rw [smul_smul]; norm_num
      rw [e, ← ha.2, ← hb.2, ← Finset.sum_add_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      show ((a i + b i) / 2) • _ = _
      rw [← add_smul, smul_smul]; congr 1; ring
  unfold simplexInterpolant
  rw [coords_eq hk hp ha, coords_eq hk hp hb, coords_eq hk hp hw, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_); ring

theorem box_bound {k r : ℕ} {p : Fin (r+1) → ZVec k} {x : ZVec k}
    (hx : realVec x ∈ DilatedSimplex p) (j : Fin k) :
    |x j| ≤ ∑ i, ∑ j', |(k : ℤ) * p i j'| := by
  obtain ⟨μ, h0, h1, h2⟩ := (mem_hull_iff _ _).1 hx
  have hxj : (x j : ℝ) = ∑ i, μ i * (((k : ℤ) * p i j : ℤ) : ℝ) := by
    have := congrFun h2 j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, realVec] at this
    rw [← this]
  have hle : ∀ i, μ i ≤ 1 := fun i => by
    rw [← h1]; exact Finset.single_le_sum (fun l _ => h0 l) (Finset.mem_univ i)
  have : |(x j : ℝ)| ≤ ((∑ i, ∑ j', |(k : ℤ) * p i j'| : ℤ) : ℝ) := by
    rw [hxj]
    calc |∑ i, μ i * (((k : ℤ) * p i j : ℤ) : ℝ)|
        ≤ ∑ i, |μ i * (((k : ℤ) * p i j : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |(((k : ℤ) * p i j : ℤ) : ℝ)| := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          rw [abs_mul, abs_of_nonneg (h0 i)]
          exact mul_le_of_le_one_left (abs_nonneg _) (hle i)
      _ ≤ ∑ i, ∑ j', |(((k : ℤ) * p i j' : ℤ) : ℝ)| := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          exact Finset.single_le_sum (f := fun j' => |(((k : ℤ) * p i j' : ℤ) : ℝ)|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      _ = ((∑ i, ∑ j', |(k : ℤ) * p i j'| : ℤ) : ℝ) := by push_cast; rfl
  exact_mod_cast this

theorem simplex_jensen' {k r : ℕ} (hk : 0 < k) (hr : r ≤ k)
    (h : ZVec k → ℝ) (hh : MidpointConvex h)
    (p : Fin (r+1) → ZVec k) (hp : IndependentPoints p) :
    ∀ w : ZVec k, realVec w ∈ DilatedSimplex p →
      h w ≤ simplexInterpolant h p (realVec w) := by
  classical
  intro w hw
  by_contra hlt
  push Not at hlt
  set B : ℤ := ∑ i, ∑ j', |(k : ℤ) * p i j'| with hB
  let g : ZVec k → ℝ := fun x => h x - simplexInterpolant h p (realVec x)
  let S : Finset (ZVec k) := (Fintype.piFinset fun _ => Finset.Icc (-B) B).filter
    (fun x => realVec x ∈ DilatedSimplex p)
  have memS : ∀ x, realVec x ∈ DilatedSimplex p → x ∈ S := by
    intro x hx
    simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
    refine ⟨fun j => ?_, hx⟩
    have := box_bound hx j; rw [abs_le] at this; exact this
  have hwS := memS w hw
  obtain ⟨w0, hw0S, hw0⟩ := Finset.exists_max_image S g ⟨w, hwS⟩
  let T := S.filter (fun x => g x = g w0)
  obtain ⟨w1, hw1T, hw1⟩ := Finset.exists_max_image T (fun x => ∑ j, (x j) ^ 2)
    ⟨w0, by simp [T, hw0S]⟩
  simp only [T, Finset.mem_filter] at hw1T
  obtain ⟨hw1S, hgw1⟩ := hw1T
  have hw1P : realVec w1 ∈ DilatedSimplex p := (Finset.mem_filter.1 hw1S).2
  have gpos : 0 < g w1 := by
    rw [hgw1]; have := hw0 w hwS; simp only [g] at this ⊢; linarith
  have hnv : ∀ i, w1 ≠ (k : ℤ) • p i := by
    intro i he
    have : g w1 = 0 := by simp only [g]; rw [he, interp_vertex hk hp h i]; ring
    linarith
  obtain ⟨u, v, hu, hv, huv, hsum⟩ := simplex_midpoints hk hr p hp w1 hw1P hnv
  have hm := hh u v w1 hsum
  have hA := interp_mid hk hp h hu hv hsum
  have hgu := hw0 u (memS u hu)
  have hgv := hw0 v (memS v hv)
  have eu : g u = g w0 := by simp only [g] at *; linarith
  have ev : g v = g w0 := by simp only [g] at *; linarith
  have nu := hw1 u (by simp [T, memS u hu, eu])
  have nv := hw1 v (by simp [T, memS v hv, ev])
  have hid : ∑ j, (2 * (u j) ^ 2 + 2 * (v j) ^ 2) = ∑ j, (4 * (w1 j) ^ 2 + (u j - v j) ^ 2) := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have := congrFun hsum j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    have e : u j = 2 * w1 j - v j := by linarith
    rw [e]; ring
  obtain ⟨j0, hj0⟩ : ∃ j, u j ≠ v j := by
    by_contra H; push Not at H; exact huv (funext H)
  have hpos : 0 < ∑ j, (u j - v j) ^ 2 := by
    have : 0 < (u j0 - v j0) ^ 2 := by
      have : u j0 - v j0 ≠ 0 := sub_ne_zero.2 hj0
      positivity
    exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun j => (u j - v j) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j0))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hid
  linarith

end FourBlockIP350.Main.LAT1

open FourBlockIP350.Main in
theorem solution {k r : ℕ} (hk : 0 < k) (hr : r ≤ k)
    (h : ZVec k → ℝ) (hh : MidpointConvex h)
    (p : Fin (r+1) → ZVec k) (hp : IndependentPoints p) :
    ∀ w : ZVec k, realVec w ∈ DilatedSimplex p →
      h w ≤ simplexInterpolant h p (realVec w) :=
  FourBlockIP350.Main.LAT1.simplex_jensen' hk hr h hh p hp

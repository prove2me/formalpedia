-- Prove2me | solution 1 for CoupledMinMaxHardness.theorem_B_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:26:52.517343+00:00
-- url     : https://prove2.me/submissions/0cb01291-ca4d-4cb7-9fe1-f7853c010dfa

import Mathlib
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry
import Definitions.hex_11.hex_06.Def_CoupledMinMaxHardness_MinMax

set_option autoImplicit false


open scoped Matrix

namespace CoupledMinMaxHardness.MSH

theorem nrm_eq {d : ℕ} (u : Fin d → ℝ) :
    nrm u = ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))‖ := by
  rw [EuclideanSpace.norm_eq]; unfold nrm
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_; simp [sq_abs]

theorem nrm_nonneg {d : ℕ} (u : Fin d → ℝ) : 0 ≤ nrm u := Real.sqrt_nonneg _

theorem nrm_add_le {d : ℕ} (u v : Fin d → ℝ) : nrm (u + v) ≤ nrm u + nrm v := by
  rw [nrm_eq, nrm_eq, nrm_eq, WithLp.toLp_add]; exact norm_add_le _ _

theorem nrm_sub_le {d : ℕ} (u v : Fin d → ℝ) : nrm (u - v) ≤ nrm u + nrm v := by
  rw [nrm_eq, nrm_eq, nrm_eq, WithLp.toLp_sub]; exact norm_sub_le _ _

theorem nrm_neg {d : ℕ} (u : Fin d → ℝ) : nrm (-u) = nrm u := by
  unfold nrm; simp

theorem nrm_sub_comm {d : ℕ} (u v : Fin d → ℝ) : nrm (u - v) = nrm (v - u) := by
  rw [← neg_sub, nrm_neg]

theorem nrm_smul {d : ℕ} (a : ℝ) (u : Fin d → ℝ) : nrm (a • u) = |a| * nrm u := by
  rw [nrm_eq, nrm_eq, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

theorem abs_le_nrm {d : ℕ} (u : Fin d → ℝ) (i : Fin d) : |u i| ≤ nrm u := by
  unfold nrm
  apply Real.abs_le_sqrt
  exact Finset.single_le_sum (f := fun j => u j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

theorem nrm_eq_zero {d : ℕ} (u : Fin d → ℝ) (h : nrm u = 0) : u = 0 := by
  rw [nrm_eq, norm_eq_zero] at h
  have := congrArg (WithLp.ofLp) h
  simpa using this

theorem abs_dot_le {d : ℕ} (u v : Fin d → ℝ) : |dot u v| ≤ nrm u * nrm v := by
  unfold dot nrm
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  apply Real.abs_le_sqrt
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem nrm_cube_sub_le {d : ℕ} (u v : Fin d → ℝ) (hu : u ∈ cube d) (hv : v ∈ cube d) :
    nrm (u - v) ≤ Real.sqrt d := by
  unfold nrm
  apply Real.sqrt_le_sqrt
  have : ∀ i, (u - v) i ^ 2 ≤ 1 := by
    intro i
    have b1 := hu.1 i; have b2 := hu.2 i; have b3 := hv.1 i; have b4 := hv.2 i
    simp only [Pi.zero_apply, Pi.one_apply] at b1 b2 b3 b4
    simp only [Pi.sub_apply]; nlinarith
  calc ∑ i, (u - v) i ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => this i
    _ = d := by simp

end CoupledMinMaxHardness.MSH


open scoped Matrix

namespace CoupledMinMaxHardness.MSC2

theorem nrm_sq {d : ℕ} (u : Fin d → ℝ) : nrm u ^ 2 = ∑ i, u i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)

theorem nrm_nonneg {d : ℕ} (u : Fin d → ℝ) : 0 ≤ nrm u := Real.sqrt_nonneg _

theorem continuous_nrm_sub {d : ℕ} (v : Fin d → ℝ) : Continuous fun q : Fin d → ℝ => nrm (v - q) := by
  unfold nrm
  simp only [Pi.sub_apply]
  fun_prop

/-- On a nonempty compact convex set, `proj` is a nearest point and satisfies the obtuse-angle
criterion. -/
theorem proj_spec {d : ℕ} (S : Set (Fin d → ℝ)) (hS : IsCompact S) (hc : Convex ℝ S)
    (hne : S.Nonempty) (v : Fin d → ℝ) :
    proj S v ∈ S ∧ ∀ q ∈ S, dot (v - proj S v) (q - proj S v) ≤ 0 := by
  classical
  have hex : ∃ p, IsProj S v p := by
    obtain ⟨p, hp, hmin⟩ := hS.exists_isMinOn hne (continuous_nrm_sub v).continuousOn
    exact ⟨p, hp, fun q hq => hmin hq⟩
  have hP : IsProj S v (proj S v) := by
    unfold proj; rw [dif_pos hex]; exact hex.choose_spec
  refine ⟨hP.1, fun q hq => ?_⟩
  set p := proj S v
  set a : Fin d → ℝ := v - p
  set b : Fin d → ℝ := q - p
  set D := dot a b
  set B := ∑ i, b i ^ 2
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => sq_nonneg _
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 → 2 * t * D ≤ t ^ 2 * B := by
    intro t ht0 ht1
    have hmem : p + t • (q - p) ∈ S := by
      have := hc hP.1 hq (by linarith : (0:ℝ) ≤ 1 - t) ht0.le (by ring)
      convert this using 1
      ext i; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hle := hP.2 _ hmem
    have hsq : nrm (v - p) ^ 2 ≤ nrm (v - (p + t • (q - p))) ^ 2 :=
      pow_le_pow_left₀ (nrm_nonneg _) hle 2
    rw [nrm_sq, nrm_sq] at hsq
    have e : ∑ i, (v - (p + t • (q - p))) i ^ 2 = ∑ i, (v - p) i ^ 2 - 2 * t * D + t ^ 2 * B := by
      simp only [D, B, dot, a, b, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    linarith
  by_contra hD
  push Not at hD
  set t := min 1 (D / (B + 1))
  have ht0 : 0 < t := lt_min one_pos (div_pos hD (by linarith))
  have ht1 : t ≤ 1 := min_le_left _ _
  have htD : t ≤ D / (B + 1) := min_le_right _ _
  have h := key t ht0 ht1
  have h2 : 2 * D ≤ t * B := by nlinarith
  have h3 : t * B < D := by
    have : t * (B + 1) ≤ D := by rwa [le_div_iff₀ (by linarith)] at htD
    nlinarith
  linarith

/-! Pieces and constraint slices. -/

theorem foldl_max_le_iff {d : ℕ} (x y : Fin d → ℝ) (ν : ℝ) :
    ∀ (hs : List (BPiece d)) (a : ℝ),
      hs.foldl (fun acc h' => max acc (h'.eval x y)) a ≤ ν ↔ a ≤ ν ∧ ∀ h ∈ hs, h.eval x y ≤ ν
  | [], a => by simp
  | h :: hs, a => by
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    rw [foldl_max_le_iff x y ν hs, max_le_iff]
    tauto

theorem gval_le_iff {d : ℕ} (g : List (BPiece d)) (hg : g ≠ []) (x y : Fin d → ℝ) (ν : ℝ) :
    gval g x y ≤ ν ↔ ∀ h ∈ g, h.eval x y ≤ ν := by
  cases g with
  | nil => exact absurd rfl hg
  | cons h hs =>
    simp only [gval, List.mem_cons, forall_eq_or_imp]
    exact foldl_max_le_iff x y ν hs _

theorem continuous_eval {d : ℕ} (h : BPiece d) :
    Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) => h.eval p.1 p.2 := by
  unfold BPiece.eval dot
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

theorem continuous_foldl {d : ℕ} :
    ∀ (hs : List (BPiece d)) (a : (Fin d → ℝ) × (Fin d → ℝ) → ℝ), Continuous a →
      Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
        hs.foldl (fun acc h' => max acc (h'.eval p.1 p.2)) (a p)
  | [], a, ha => by simpa using ha
  | h :: hs, a, ha => by
    simp only [List.foldl_cons]
    exact continuous_foldl hs (fun p => max (a p) (h.eval p.1 p.2))
      (ha.max (continuous_eval h))

theorem continuous_gval {d : ℕ} (g : List (BPiece d)) :
    Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) => gval g p.1 p.2 := by
  cases g with
  | nil => simp only [gval]; exact continuous_const
  | cons h hs =>
    simp only [gval]
    exact continuous_foldl hs (fun p => h.eval p.1 p.2) (continuous_eval h)

theorem eval_comb_x {d : ℕ} (h : BPiece d) (x1 x2 y : Fin d → ℝ) (a b : ℝ) (hab : a + b = 1) :
    h.eval (a • x1 + b • x2) y = a * h.eval x1 y + b * h.eval x2 y := by
  unfold BPiece.eval dot
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have e1 : ∑ i, (a * x1 i + b * x2 i) * (h.B *ᵥ y) i =
      a * ∑ i, x1 i * (h.B *ᵥ y) i + b * ∑ i, x2 i * (h.B *ᵥ y) i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, h.b1 i * (a * x1 i + b * x2 i) =
      a * ∑ i, h.b1 i * x1 i + b * ∑ i, h.b1 i * x2 i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2]
  have : b = 1 - a := by linarith
  subst this
  ring

theorem eval_comb_y {d : ℕ} (h : BPiece d) (x y1 y2 : Fin d → ℝ) (a b : ℝ) (hab : a + b = 1) :
    h.eval x (a • y1 + b • y2) = a * h.eval x y1 + b * h.eval x y2 := by
  unfold BPiece.eval dot
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have e1 : ∑ i, x i * (a * (h.B *ᵥ y1) i + b * (h.B *ᵥ y2) i) =
      a * ∑ i, x i * (h.B *ᵥ y1) i + b * ∑ i, x i * (h.B *ᵥ y2) i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, h.b2 i * (a * y1 i + b * y2 i) =
      a * ∑ i, h.b2 i * y1 i + b * ∑ i, h.b2 i * y2 i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2]
  have : b = 1 - a := by linarith
  subst this
  ring

theorem gval_comb_x {d : ℕ} (g : List (BPiece d)) (x1 x2 y : Fin d → ℝ) (a b ν : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (h1 : gval g x1 y ≤ ν) (h2 : gval g x2 y ≤ ν) :
    gval g (a • x1 + b • x2) y ≤ ν := by
  rcases eq_or_ne g [] with rfl | hg
  · simpa [gval] using h1
  rw [gval_le_iff g hg] at h1 h2 ⊢
  intro h hh
  rw [eval_comb_x h x1 x2 y a b hab]
  have e1 := mul_le_mul_of_nonneg_left (h1 h hh) ha
  have e2 := mul_le_mul_of_nonneg_left (h2 h hh) hb
  have e3 : a * ν + b * ν = ν := by rw [← add_mul, hab, one_mul]
  linarith

theorem gval_comb_y {d : ℕ} (g : List (BPiece d)) (x y1 y2 : Fin d → ℝ) (a b ν : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (h1 : gval g x y1 ≤ ν) (h2 : gval g x y2 ≤ ν) :
    gval g x (a • y1 + b • y2) ≤ ν := by
  rcases eq_or_ne g [] with rfl | hg
  · simpa [gval] using h1
  rw [gval_le_iff g hg] at h1 h2 ⊢
  intro h hh
  rw [eval_comb_y h x y1 y2 a b hab]
  have e1 := mul_le_mul_of_nonneg_left (h1 h hh) ha
  have e2 := mul_le_mul_of_nonneg_left (h2 h hh) hb
  have e3 : a * ν + b * ν = ν := by rw [← add_mul, hab, one_mul]
  linarith

theorem isCompact_cube (d : ℕ) : IsCompact (cube d) := isCompact_Icc

theorem convex_cube (d : ℕ) : Convex ℝ (cube d) := convex_Icc 0 1

theorem K1_compact {d : ℕ} (g : List (BPiece d)) (ν : ℝ) (y : Fin d → ℝ) :
    IsCompact (K1 g ν y) := by
  have hcl : IsClosed {x : Fin d → ℝ | gval g x y ≤ ν} :=
    isClosed_le ((continuous_gval g).comp (Continuous.prodMk continuous_id continuous_const))
      continuous_const
  exact (isCompact_cube d).inter_right hcl

theorem K2_compact {d : ℕ} (g : List (BPiece d)) (ν : ℝ) (x : Fin d → ℝ) :
    IsCompact (K2 g ν x) := by
  have hcl : IsClosed {y : Fin d → ℝ | gval g x y ≤ ν} :=
    isClosed_le ((continuous_gval g).comp (Continuous.prodMk continuous_const continuous_id))
      continuous_const
  exact (isCompact_cube d).inter_right hcl

theorem K1_convex {d : ℕ} (g : List (BPiece d)) (ν : ℝ) (y : Fin d → ℝ) :
    Convex ℝ (K1 g ν y) := by
  intro x1 h1 x2 h2 a b ha hb hab
  exact ⟨convex_cube d h1.1 h2.1 ha hb hab, gval_comb_x g x1 x2 y a b ν ha hb hab h1.2 h2.2⟩

theorem K2_convex {d : ℕ} (g : List (BPiece d)) (ν : ℝ) (x : Fin d → ℝ) :
    Convex ℝ (K2 g ν x) := by
  intro y1 h1 y2 h2 a b ha hb hab
  exact ⟨convex_cube d h1.1 h2.1 ha hb hab, gval_comb_y g x y1 y2 a b ν ha hb hab h1.2 h2.2⟩

/-- Core of Lemma C.2: if `z ∈ S` and `gᵀ(z′ − z) ≥ −β` on `S`, then `∥z − Π_S(z − g)∥² ≤ β`. -/
theorem proj_residual {d : ℕ} (S : Set (Fin d → ℝ)) (hS : IsCompact S) (hc : Convex ℝ S)
    (z g : Fin d → ℝ) (hz : z ∈ S) (β : ℝ) (hβ : ∀ z' ∈ S, dot g (z' - z) ≥ -β) :
    nrm (z - proj S (z - g)) ^ 2 ≤ β := by
  obtain ⟨hp, hvi⟩ := proj_spec S hS hc ⟨z, hz⟩ (z - g)
  set p := proj S (z - g)
  have h1 := hvi z hz
  have h2 := hβ p hp
  rw [nrm_sq]
  have e : ∑ i, (z - p) i ^ 2 = dot (z - g - p) (z - p) - dot g (p - z) := by
    simp only [dot, Pi.sub_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

end CoupledMinMaxHardness.MSC2


open Set

namespace CoupledMinMaxHardness.MSB3P
open CoupledMinMaxHardness.MSH

theorem dot_sub_left {d : ℕ} (a b w : Fin d → ℝ) : dot (a - b) w = dot a w - dot b w := by
  simp only [dot, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem dot_sub_right {d : ℕ} (a b w : Fin d → ℝ) : dot w (a - b) = dot w a - dot w b := by
  simp only [dot, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem dot_smul_right {d : ℕ} (t : ℝ) (v w : Fin d → ℝ) : dot v (t • w) = t * dot v w := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem dot_neg_left {d : ℕ} (v w : Fin d → ℝ) : dot (-v) w = -dot v w := by
  simp [dot, Finset.sum_neg_distrib]

theorem small_pos (a K : ℝ) (hK : 0 ≤ K) (h : ∀ t : ℝ, 0 < t → t ≤ 1 → a ≤ K * t) : a ≤ 0 := by
  by_contra ha
  push_neg at ha
  set t := min 1 (a / (2 * (K + 1))) with ht
  have hpos : 0 < a / (2 * (K + 1)) := div_pos ha (by linarith)
  have t0 : 0 < t := lt_min one_pos hpos
  have t1 : t ≤ 1 := min_le_left _ _
  have t2 : t ≤ a / (2 * (K + 1)) := min_le_right _ _
  have := h t t0 t1
  have h3 : K * t ≤ K * (a / (2 * (K + 1))) := mul_le_mul_of_nonneg_left t2 hK
  have h4 : K * (a / (2 * (K + 1))) < a := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
  linarith

theorem nrm_ball_convex {d : ℕ} (x : Fin d → ℝ) (δ : ℝ) :
    Convex ℝ {v : Fin d → ℝ | nrm (v - x) ≤ δ} := by
  intro u hu v hv a b ha hb hab
  simp only [mem_setOf_eq] at hu hv ⊢
  have e : a • u + b • v - x = a • (u - x) + b • (v - x) := by
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : x i = (a + b) * x i := by rw [hab, one_mul]
    linarith
  rw [e]
  refine (nrm_add_le _ _).trans ?_
  rw [nrm_smul, nrm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  have h3 : a * δ + b * δ = δ := by rw [← add_mul, hab, one_mul]
  linarith [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_left hv hb]

theorem continuous_nrm' {d : ℕ} : Continuous (fun u : Fin d → ℝ => nrm u) :=
  Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)

/-- One player's first-order bound from a local minimum (proof of Theorem B.3 ii, pp. 32-33). -/
theorem player {d : ℕ} (φ : (Fin d → ℝ) → ℝ) (ψ : (Fin d → ℝ) → Fin d → ℝ) (L ε δ : ℝ)
    (hL : 0 ≤ L) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hdesc : ∀ u ∈ cube d, ∀ v ∈ cube d, |φ v - φ u - dot (ψ u) (v - u)| ≤ L / 2 * nrm (v - u) ^ 2)
    (hlip : ∀ u ∈ cube d, ∀ v ∈ cube d, nrm (ψ u - ψ v) ≤ L * nrm (u - v))
    (hcont : ContinuousOn φ (cube d))
    (K : Set (Fin d → ℝ)) (hKc : IsCompact K) (hKconv : Convex ℝ K) (hKsub : K ⊆ cube d)
    (x : Fin d → ℝ) (hx : x ∈ K)
    (hloc : ∀ v ∈ K, nrm (v - x) ≤ δ → φ x ≤ φ v + ε) :
    ∀ v ∈ K, dot (ψ x) (v - x) ≥ -(max (Real.sqrt d) δ * (3 / 2 * L * δ + ε / δ)) := by
  set S := {v | v ∈ K ∧ nrm (v - x) ≤ δ} with hS
  have hSc : IsCompact S := hKc.inter_right (isClosed_le
    (continuous_nrm'.comp (continuous_id.sub continuous_const)) continuous_const)
  have hSconv : Convex ℝ S := hKconv.inter (nrm_ball_convex x δ)
  have hxS : x ∈ S := ⟨hx, by rw [sub_self]; simp [nrm]; exact hδ.le⟩
  obtain ⟨xh, hxhS, hmin⟩ := hSc.exists_isMinOn ⟨x, hxS⟩ (hcont.mono fun v hv => hKsub hv.1)
  have hxhc : xh ∈ cube d := hKsub hxhS.1
  have hxc : x ∈ cube d := hKsub hx
  -- (8): first-order optimality at the minimizer
  have h8 : ∀ v ∈ S, 0 ≤ dot (ψ xh) (v - xh) := by
    intro v hv
    have hvc : v ∈ cube d := hKsub hv.1
    have key : ∀ t : ℝ, 0 < t → t ≤ 1 →
        -dot (ψ xh) (v - xh) ≤ (L / 2 * nrm (v - xh) ^ 2) * t := by
      intro t t0 t1
      have hvt : xh + t • (v - xh) ∈ S := by
        have : xh + t • (v - xh) = (1 - t) • xh + t • v := by
          ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
        rw [this]; exact hSconv hxhS hv (by linarith) t0.le (by ring)
      have hm := hmin hvt
      have hd := hdesc xh hxhc _ (hKsub hvt.1)
      have e1 : xh + t • (v - xh) - xh = t • (v - xh) := by abel
      rw [e1, dot_smul_right, nrm_smul, abs_of_pos t0] at hd
      have hm' : φ xh ≤ φ (xh + t • (v - xh)) := hm
      have := (abs_le.mp hd).2
      have h2 : t * (-dot (ψ xh) (v - xh)) ≤ t * ((L / 2 * nrm (v - xh) ^ 2) * t) := by
        nlinarith
      exact le_of_mul_le_mul_left h2 t0
    have := small_pos _ _ (by have := nrm_nonneg (v - xh); positivity) key
    linarith
  -- (9)
  have hxh_loc := hloc xh hxhS.1 hxhS.2
  have hd9 := hdesc xh hxhc x hxc
  have hxhx : nrm (x - xh) ≤ δ := by rw [nrm_sub_comm]; exact hxhS.2
  have hsq : nrm (x - xh) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (nrm_nonneg _) hxhx 2
  have h9 : dot (ψ xh) (x - xh) ≤ L / 2 * δ ^ 2 + ε := by
    have := (abs_le.mp hd9).1
    have : L / 2 * nrm (x - xh) ^ 2 ≤ L / 2 * δ ^ 2 := mul_le_mul_of_nonneg_left hsq (by linarith)
    linarith
  -- bound on S
  set C := 3 / 2 * L * δ ^ 2 + ε with hC
  have hSb : ∀ v ∈ S, dot (ψ x) (v - x) ≥ -C := by
    intro v hv
    have a1 := h8 v hv
    have e : v - xh = (v - x) + (x - xh) := by abel
    have a2 : dot (ψ xh) (v - xh) = dot (ψ xh) (v - x) + dot (ψ xh) (x - xh) := by
      rw [e]; simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    have a3 : dot (ψ xh) (v - x) = dot (ψ x) (v - x) + dot (ψ xh - ψ x) (v - x) := by
      rw [dot_sub_left]; ring
    have a4 := abs_dot_le (ψ xh - ψ x) (v - x)
    have a5 : nrm (ψ xh - ψ x) * nrm (v - x) ≤ (L * δ) * δ := by
      apply mul_le_mul _ hv.2 (nrm_nonneg _) (by positivity)
      calc nrm (ψ xh - ψ x) ≤ L * nrm (xh - x) := hlip xh hxhc x hxc
        _ ≤ L * δ := mul_le_mul_of_nonneg_left hxhS.2 hL
    have a6 := le_abs_self (dot (ψ xh - ψ x) (v - x))
    rw [hC]; nlinarith
  intro v hv
  have hm1 : δ ≤ max (Real.sqrt d) δ := le_max_right _ _
  have hmpos : 0 < max (Real.sqrt d) δ := lt_of_lt_of_le hδ hm1
  have hCnn : 0 ≤ C := by rw [hC]; positivity
  have hCeq : max (Real.sqrt d) δ * (3 / 2 * L * δ + ε / δ) = max (Real.sqrt d) δ / δ * C := by
    rw [hC]; field_simp
  rw [hCeq]
  set r := nrm (v - x) with hr
  by_cases hrδ : r ≤ δ
  · have := hSb v ⟨hv, hrδ⟩
    have : C ≤ max (Real.sqrt d) δ / δ * C := by
      have : 1 ≤ max (Real.sqrt d) δ / δ := (one_le_div hδ).mpr hm1
      nlinarith
    linarith
  · push_neg at hrδ
    have hr0 : 0 < r := lt_trans hδ hrδ
    set s := δ / r with hs
    have s0 : 0 < s := div_pos hδ hr0
    have s1 : s ≤ 1 := (div_le_one hr0).mpr hrδ.le
    have hvs : x + s • (v - x) ∈ S := by
      refine ⟨?_, ?_⟩
      · have : x + s • (v - x) = (1 - s) • x + s • v := by
          ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
        rw [this]; exact hKconv hx hv (by linarith) s0.le (by ring)
      · have : x + s • (v - x) - x = s • (v - x) := by abel
        rw [this, nrm_smul, abs_of_pos s0, ← hr, hs, div_mul_cancel₀ _ hr0.ne']
    have hb := hSb _ hvs
    have e : x + s • (v - x) - x = s • (v - x) := by abel
    rw [e, dot_smul_right] at hb
    have hrd : r ≤ Real.sqrt d := nrm_cube_sub_le v x (hKsub hv) hxc
    have hrm : r ≤ max (Real.sqrt d) δ := hrd.trans (le_max_left _ _)
    -- dot ≥ -C / s = -C r / δ ≥ -C max / δ
    have h1 : -C / s ≤ dot (ψ x) (v - x) := by
      rw [div_le_iff₀ s0]; linarith
    have h2 : -C / s = -(r / δ * C) := by rw [hs]; field_simp
    have h3 : r / δ * C ≤ max (Real.sqrt d) δ / δ * C :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hrm hδ.le) hCnn
    linarith

end CoupledMinMaxHardness.MSB3P


open Set

namespace CoupledMinMaxHardness.MSB3A

theorem taylor1D (g g' : ℝ → ℝ) (K : ℝ)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Icc 0 1) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, |g' t - g' 0| ≤ K * t) :
    |g 1 - g 0 - g' 0| ≤ K / 2 := by
  have hint : interior (Icc (0 : ℝ) 1) = Ioo 0 1 := interior_Icc
  have hcont : ContinuousOn g (Icc 0 1) := fun t ht => (hd t ht).continuousWithinAt
  set h1 : ℝ → ℝ := fun t => g t - g 0 - t * g' 0 - K / 2 * t ^ 2 with hh1
  set h2 : ℝ → ℝ := fun t => g t - g 0 - t * g' 0 + K / 2 * t ^ 2 with hh2
  have hder1 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt h1 (g' t - g' 0 - K * t) (Icc 0 1) t := by
    intro t ht
    have := ((((hd t ht).sub_const (g 0)).sub ((hasDerivWithinAt_id t _).mul_const (g' 0))).sub
      (((hasDerivWithinAt_id t _).pow 2).const_mul (K / 2)))
    have e : g' t - g' 0 - K * t = g' t - 1 * g' 0 - K / 2 * (((2 : ℕ) : ℝ) * id t ^ (2 - 1) * 1) := by
      simp; ring
    rw [e]; exact this
  have hder2 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt h2 (g' t - g' 0 + K * t) (Icc 0 1) t := by
    intro t ht
    have := ((((hd t ht).sub_const (g 0)).sub ((hasDerivWithinAt_id t _).mul_const (g' 0))).add
      (((hasDerivWithinAt_id t _).pow 2).const_mul (K / 2)))
    have e : g' t - g' 0 + K * t = g' t - 1 * g' 0 + K / 2 * (((2 : ℕ) : ℝ) * id t ^ (2 - 1) * 1) := by
      simp; ring
    rw [e]; exact this
  have ha : AntitoneOn h1 (Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => g' t - g' 0 - K * t) (convex_Icc 0 1)
      (fun t ht => (hder1 t ht).continuousWithinAt) (fun t ht => ?_) (fun t ht => ?_)
    · rw [hint] at ht ⊢
      exact (hder1 t (Ioo_subset_Icc_self ht)).mono Ioo_subset_Icc_self
    · rw [hint] at ht
      have := hb t (Ioo_subset_Icc_self ht)
      linarith [le_abs_self (g' t - g' 0)]
  have hm : MonotoneOn h2 (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => g' t - g' 0 + K * t) (convex_Icc 0 1)
      (fun t ht => (hder2 t ht).continuousWithinAt) (fun t ht => ?_) (fun t ht => ?_)
    · rw [hint] at ht ⊢
      exact (hder2 t (Ioo_subset_Icc_self ht)).mono Ioo_subset_Icc_self
    · rw [hint] at ht
      have := hb t (Ioo_subset_Icc_self ht)
      linarith [neg_abs_le (g' t - g' 0)]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have h1' : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl _⟩
  have a1 := ha h0 h1' zero_le_one
  have a2 := hm h0 h1' zero_le_one
  simp only [hh1, hh2] at a1 a2
  rw [abs_le]; constructor <;> nlinarith

end CoupledMinMaxHardness.MSB3A


open Set

namespace CoupledMinMaxHardness.MSB3M
open CoupledMinMaxHardness.MSH CoupledMinMaxHardness.MSB3P

theorem gradCLM_apply {d : ℕ} (u0 v0 a b : Fin d → ℝ) :
    gradCLM u0 v0 (a, b) = dot u0 a + dot v0 b := by
  simp [gradCLM, dot]

theorem dot_zero_right {d : ℕ} (v : Fin d → ℝ) : dot v 0 = 0 := by simp [dot]

theorem path_mem {d : ℕ} (x w : Fin d → ℝ) (hx : x ∈ cube d) (hxw : x + w ∈ cube d)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : x + t • w ∈ cube d := by
  have : x + t • w = (1 - t) • x + t • (x + w) := by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [this]; exact (convex_Icc (0 : Fin d → ℝ) 1) hx hxw (by linarith [ht.2]) ht.1 (by ring)

theorem hasDeriv_x {d : ℕ} (M : MMFun d) (hg : M.GradientOn) (x w y : Fin d → ℝ)
    (hx : x ∈ cube d) (hxw : x + w ∈ cube d) (hy : y ∈ cube d) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun t : ℝ => M.f (x + t • w) y) (dot (M.gx (x + t • w) y) w) (Icc 0 1) t := by
  have hp : (x + t • w, y) ∈ cube d ×ˢ cube d := ⟨path_mem x w hx hxw t ht, hy⟩
  have h1 : HasDerivAt (fun t : ℝ => x + t • w) w t := by
    simpa using ((hasDerivAt_id t).smul_const w).const_add x
  have hq : HasDerivWithinAt (fun t : ℝ => (x + t • w, y)) ((w, 0) : (Fin d → ℝ) × (Fin d → ℝ))
      (Icc 0 1) t := (h1.prodMk (hasDerivAt_const t y)).hasDerivWithinAt
  have := (hg _ hp).comp_hasDerivWithinAt t hq
    (show MapsTo (fun s : ℝ => (x + s • w, y)) (Icc 0 1) (cube d ×ˢ cube d) from
      fun s hs => ⟨path_mem x w hx hxw s hs, hy⟩)
  refine this.congr_deriv ?_
  rw [gradCLM_apply, dot_zero_right, add_zero]

theorem hasDeriv_y {d : ℕ} (M : MMFun d) (hg : M.GradientOn) (x y w : Fin d → ℝ)
    (hx : x ∈ cube d) (hy : y ∈ cube d) (hyw : y + w ∈ cube d) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun t : ℝ => M.f x (y + t • w)) (dot (M.gy x (y + t • w)) w) (Icc 0 1) t := by
  have hp : (x, y + t • w) ∈ cube d ×ˢ cube d := ⟨hx, path_mem y w hy hyw t ht⟩
  have h1 : HasDerivAt (fun t : ℝ => y + t • w) w t := by
    simpa using ((hasDerivAt_id t).smul_const w).const_add y
  have hq : HasDerivWithinAt (fun t : ℝ => (x, y + t • w)) ((0, w) : (Fin d → ℝ) × (Fin d → ℝ))
      (Icc 0 1) t := ((hasDerivAt_const t x).prodMk h1).hasDerivWithinAt
  have := (hg _ hp).comp_hasDerivWithinAt t hq
    (show MapsTo (fun s : ℝ => (x, y + s • w)) (Icc 0 1) (cube d ×ˢ cube d) from
      fun s hs => ⟨hx, path_mem y w hy hyw s hs⟩)
  refine this.congr_deriv ?_
  rw [gradCLM_apply, dot_zero_right, zero_add]

theorem nrm_le_nrm2_l {d : ℕ} (a b : Fin d → ℝ) : nrm a ≤ nrm2 a b :=
  Real.sqrt_le_sqrt (by have := Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg (b i)); linarith)

theorem nrm_le_nrm2_r {d : ℕ} (a b : Fin d → ℝ) : nrm b ≤ nrm2 a b :=
  Real.sqrt_le_sqrt (by have := Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg (a i)); linarith)

theorem nrm2_zero_r {d : ℕ} (a : Fin d → ℝ) : nrm2 a 0 = nrm a := by simp [nrm2, nrm]

theorem nrm2_zero_l {d : ℕ} (a : Fin d → ℝ) : nrm2 0 a = nrm a := by simp [nrm2, nrm]

theorem lip_gx {d : ℕ} (M : MMFun d) (L : ℝ) (hs : M.SmoothOn L) (u v y : Fin d → ℝ)
    (hu : u ∈ cube d) (hv : v ∈ cube d) (hy : y ∈ cube d) :
    nrm (M.gx u y - M.gx v y) ≤ L * nrm (u - v) := by
  have := hs u hu y hy v hv y hy
  rw [sub_self, nrm2_zero_r] at this
  exact (nrm_le_nrm2_l _ _).trans this

theorem lip_gy {d : ℕ} (M : MMFun d) (L : ℝ) (hs : M.SmoothOn L) (x u v : Fin d → ℝ)
    (hx : x ∈ cube d) (hu : u ∈ cube d) (hv : v ∈ cube d) :
    nrm (M.gy x u - M.gy x v) ≤ L * nrm (u - v) := by
  have := hs x hx u hu x hx v hv
  rw [sub_self, nrm2_zero_l] at this
  exact (nrm_le_nrm2_r _ _).trans this

theorem desc_x {d : ℕ} (M : MMFun d) (G L : ℝ) (hM : M.Promise G L) (hL : 0 ≤ L)
    (u v y : Fin d → ℝ) (hu : u ∈ cube d) (hv : v ∈ cube d) (hy : y ∈ cube d) :
    |M.f v y - M.f u y - dot (M.gx u y) (v - u)| ≤ L / 2 * nrm (v - u) ^ 2 := by
  set w := v - u with hw
  have huw : u + w = v := by rw [hw]; abel
  have hd := MSB3A.taylor1D (fun t => M.f (u + t • w) y) (fun t => dot (M.gx (u + t • w) y) w)
    (L * nrm w ^ 2) (fun t ht => hasDeriv_x M hM.2.2 u w y hu (huw ▸ hv) hy t ht) (by
      intro t ht
      simp only [zero_smul, add_zero]
      rw [← dot_sub_left]
      refine (abs_dot_le _ _).trans ?_
      have h1 := lip_gx M L hM.2.1 (u + t • w) u y (path_mem u w hu (huw ▸ hv) t ht) hu hy
      have e : u + t • w - u = t • w := by abel
      rw [e, nrm_smul, abs_of_nonneg ht.1] at h1
      calc nrm (M.gx (u + t • w) y - M.gx u y) * nrm w ≤ (L * (t * nrm w)) * nrm w :=
            mul_le_mul_of_nonneg_right h1 (nrm_nonneg _)
        _ = L * nrm w ^ 2 * t := by ring)
  simp only [one_smul, zero_smul, add_zero, huw] at hd
  linarith [hd]

theorem desc_y {d : ℕ} (M : MMFun d) (G L : ℝ) (hM : M.Promise G L) (hL : 0 ≤ L)
    (x u v : Fin d → ℝ) (hx : x ∈ cube d) (hu : u ∈ cube d) (hv : v ∈ cube d) :
    |M.f x v - M.f x u - dot (M.gy x u) (v - u)| ≤ L / 2 * nrm (v - u) ^ 2 := by
  set w := v - u with hw
  have huw : u + w = v := by rw [hw]; abel
  have hd := MSB3A.taylor1D (fun t => M.f x (u + t • w)) (fun t => dot (M.gy x (u + t • w)) w)
    (L * nrm w ^ 2) (fun t ht => hasDeriv_y M hM.2.2 x u w hx hu (huw ▸ hv) t ht) (by
      intro t ht
      simp only [zero_smul, add_zero]
      rw [← dot_sub_left]
      refine (abs_dot_le _ _).trans ?_
      have h1 := lip_gy M L hM.2.1 x (u + t • w) u hx (path_mem u w hu (huw ▸ hv) t ht) hu
      have e : u + t • w - u = t • w := by abel
      rw [e, nrm_smul, abs_of_nonneg ht.1] at h1
      calc nrm (M.gy x (u + t • w) - M.gy x u) * nrm w ≤ (L * (t * nrm w)) * nrm w :=
            mul_le_mul_of_nonneg_right h1 (nrm_nonneg _)
        _ = L * nrm w ^ 2 * t := by ring)
  simp only [one_smul, zero_smul, add_zero, huw] at hd
  linarith [hd]

theorem cont_x {d : ℕ} (M : MMFun d) (hg : M.GradientOn) (y : Fin d → ℝ) (hy : y ∈ cube d) :
    ContinuousOn (fun v => M.f v y) (cube d) := by
  intro u hu
  have h1 := (hg (u, y) ⟨hu, hy⟩).continuousWithinAt
  have h2 : ContinuousWithinAt (fun v : Fin d → ℝ => (v, y)) (cube d) u :=
    (continuous_id.prodMk continuous_const).continuousWithinAt
  exact ContinuousWithinAt.comp (g := fun q : (Fin d → ℝ) × (Fin d → ℝ) => M.f q.1 q.2)
    (f := fun v => (v, y)) h1 h2 (fun v hv => ⟨hv, hy⟩)

theorem cont_y {d : ℕ} (M : MMFun d) (hg : M.GradientOn) (x : Fin d → ℝ) (hx : x ∈ cube d) :
    ContinuousOn (fun v => M.f x v) (cube d) := by
  intro u hu
  have h1 := (hg (x, u) ⟨hx, hu⟩).continuousWithinAt
  have h2 : ContinuousWithinAt (fun v : Fin d → ℝ => (x, v)) (cube d) u :=
    (continuous_const.prodMk continuous_id).continuousWithinAt
  exact ContinuousWithinAt.comp (g := fun q : (Fin d → ℝ) × (Fin d → ℝ) => M.f q.1 q.2)
    (f := fun v => (x, v)) h1 h2 (fun v hv => ⟨hx, hv⟩)

end CoupledMinMaxHardness.MSB3M


namespace CoupledMinMaxHardness.MSB3
open CoupledMinMaxHardness.MSH CoupledMinMaxHardness.MSB3P CoupledMinMaxHardness.MSB3M

theorem alpha_le (a c : ℝ) (ha : 0 ≤ a) (hc : 0 < c) :
    1 / 8 * (Real.sqrt (a ^ 2 + 4 * c) - a) ^ 2 ≤ c := by
  set s := Real.sqrt (a ^ 2 + 4 * c) with hs
  have hs2 : s ^ 2 = a ^ 2 + 4 * c := Real.sq_sqrt (by positivity)
  have hsa : a ≤ s := by
    rw [hs]; exact Real.le_sqrt_of_sq_le (by linarith)
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hsa)]

/-- If `f` is `G`-Lipschitz with `G < 0`, no two distinct points of the cube exist. -/
theorem eq_of_neg_lip {d : ℕ} (M : MMFun d) (G : ℝ) (hG : G < 0) (hl : M.LipschitzOn G)
    (x x' y y' : Fin d → ℝ) (hx : x ∈ cube d) (hx' : x' ∈ cube d) (hy : y ∈ cube d)
    (hy' : y' ∈ cube d) : x = x' ∧ y = y' := by
  have h := hl x hx y hy x' hx' y' hy'
  have h0 : 0 ≤ nrm2 (x - x') (y - y') := Real.sqrt_nonneg _
  have h1 : nrm2 (x - x') (y - y') = 0 := by
    have := abs_nonneg (M.f x y - M.f x' y'); nlinarith
  have h2 : nrm (x - x') = 0 := le_antisymm (h1 ▸ nrm_le_nrm2_l _ _) (nrm_nonneg _)
  have h3 : nrm (y - y') = 0 := le_antisymm (h1 ▸ nrm_le_nrm2_r _ _) (nrm_nonneg _)
  exact ⟨sub_eq_zero.mp (nrm_eq_zero _ h2), sub_eq_zero.mp (nrm_eq_zero _ h3)⟩

end CoupledMinMaxHardness.MSB3

open CoupledMinMaxHardness CoupledMinMaxHardness.MSH CoupledMinMaxHardness.MSB3P
  CoupledMinMaxHardness.MSB3M CoupledMinMaxHardness.MSB3 in
theorem solution {d : ℕ} (M : MMFun d) (G L : ℝ) (hM : M.Promise G L)
    (g1 g2 : List (BPiece d)) (hg1 : ConstraintOK g1) (hg2 : ConstraintOK g2)
    (ε δ ν : ℝ) (hL : 0 < L) (hε : 0 < ε) (hδ : 0 < δ) (hν : 0 ≤ ν)
    (hLR : LocalRegime ε δ L) :
    (∀ x ∈ cube d, ∀ y ∈ cube d, gval g1 x y ≤ ν → gval g2 x y ≤ ν →
      (∀ x' ∈ K1 g1 ν y, ∀ y' ∈ K2 g2 ν x,
        M.pseudoPair x y x' y' ≥
          -(1 / 8 * (Real.sqrt ((G + δ) ^ 2 + 4 * (ε - L / 2 * δ ^ 2)) - (G + δ)) ^ 2)) →
      IsLocalSol M g1 g2 ε δ ν x y) ∧
    (∀ x y : Fin d → ℝ, IsLocalSol M g1 g2 ε δ ν x y →
      gval g1 x y ≤ ν ∧ gval g2 x y ≤ ν ∧
      ∀ x' ∈ K1 g1 ν y, ∀ y' ∈ K2 g2 ν x,
        M.pseudoPair x y x' y' ≥ -(max (Real.sqrt d) δ * (3 * L * δ + 2 * ε / δ))) := by
  -- the local regime gives `c := ε - L/2 δ² > 0`
  have hc : 0 < ε - L / 2 * δ ^ 2 := by
    have h1 : δ ^ 2 < 2 * ε / L := by
      have := hLR
      unfold LocalRegime at this
      have h0 : 0 ≤ δ := hδ.le
      calc δ ^ 2 < Real.sqrt (2 * ε / L) ^ 2 := by gcongr
        _ = 2 * ε / L := Real.sq_sqrt (by positivity)
    rw [lt_div_iff₀ hL] at h1
    nlinarith
  set α := 1 / 8 * (Real.sqrt ((G + δ) ^ 2 + 4 * (ε - L / 2 * δ ^ 2)) - (G + δ)) ^ 2 with hα
  refine ⟨fun x hx y hy hg1x hg2x hVI => ⟨hx, hy, hg1x, hg2x, fun x' hx' hd => ?_,
    fun y' hy' hd => ?_⟩, fun x y hsol => ?_⟩
  · -- x-player of part i)
    by_cases hG : G < 0
    · obtain ⟨rfl, -⟩ := eq_of_neg_lip M G hG hM.1 x x' y y hx hx'.1 hy hy
      linarith
    push_neg at hG
    have hαc : α ≤ ε - L / 2 * δ ^ 2 := alpha_le (G + δ) _ (by linarith) hc
    have hv := hVI x' hx' y ⟨hy, hg2x⟩
    simp only [MMFun.pseudoPair, sub_self, dot_zero_right, neg_zero, add_zero] at hv
    have hdesc := desc_x M G L hM hL.le x x' y hx hx'.1 hy
    have hsq : nrm (x' - x) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (nrm_nonneg _) hd 2
    have := (abs_le.mp hdesc).1
    have : L / 2 * nrm (x' - x) ^ 2 ≤ L / 2 * δ ^ 2 := mul_le_mul_of_nonneg_left hsq (by linarith)
    linarith
  · -- y-player of part i)
    by_cases hG : G < 0
    · obtain ⟨-, rfl⟩ := eq_of_neg_lip M G hG hM.1 x x y y' hx hx hy hy'.1
      linarith
    push_neg at hG
    have hαc : α ≤ ε - L / 2 * δ ^ 2 := alpha_le (G + δ) _ (by linarith) hc
    have hv := hVI x ⟨hx, hg1x⟩ y' hy'
    simp only [MMFun.pseudoPair, sub_self, dot_zero_right, zero_add] at hv
    have hdesc := desc_y M G L hM hL.le x y y' hx hy hy'.1
    have hsq : nrm (y' - y) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (nrm_nonneg _) hd 2
    have := (abs_le.mp hdesc).2
    have : L / 2 * nrm (y' - y) ^ 2 ≤ L / 2 * δ ^ 2 := mul_le_mul_of_nonneg_left hsq (by linarith)
    linarith
  · -- part ii)
    obtain ⟨hx, hy, hg1x, hg2x, hlx, hly⟩ := hsol
    refine ⟨hg1x, hg2x, fun x' hx' y' hy' => ?_⟩
    have hX := player (fun v => M.f v y) (fun v => M.gx v y) L ε δ hL.le hδ hε.le
      (fun u hu v hv => desc_x M G L hM hL.le u v y hu hv hy)
      (fun u hu v hv => lip_gx M L hM.2.1 u v y hu hv hy)
      (cont_x M hM.2.2 y hy) (K1 g1 ν y) (MSC2.K1_compact g1 ν y) (MSC2.K1_convex g1 ν y)
      (fun v hv => hv.1) x ⟨hx, hg1x⟩ hlx x' hx'
    have hY := player (fun v => -M.f x v) (fun v => -M.gy x v) L ε δ hL.le hδ hε.le
      (fun u hu v hv => by
        have := desc_y M G L hM hL.le x u v hx hu hv
        rw [dot_neg_left]
        rw [show -M.f x v - -M.f x u - -dot (M.gy x u) (v - u) =
          -(M.f x v - M.f x u - dot (M.gy x u) (v - u)) by ring, abs_neg]
        exact this)
      (fun u hu v hv => by
        have := lip_gy M L hM.2.1 x u v hx hu hv
        rw [show -M.gy x u - -M.gy x v = -(M.gy x u - M.gy x v) by abel, nrm_neg]
        exact this)
      (fun u hu => (cont_y M hM.2.2 x hx u hu).neg) (K2 g2 ν x) (MSC2.K2_compact g2 ν x)
      (MSC2.K2_convex g2 ν x) (fun v hv => hv.1) y ⟨hy, hg2x⟩
      (fun v hv hd => by have := hly v hv hd; linarith) y' hy'
    simp only [dot_neg_left] at hY
    simp only [MMFun.pseudoPair]
    have e : max (Real.sqrt d) δ * (3 * L * δ + 2 * ε / δ) =
        2 * (max (Real.sqrt d) δ * (3 / 2 * L * δ + ε / δ)) := by ring

    linarith

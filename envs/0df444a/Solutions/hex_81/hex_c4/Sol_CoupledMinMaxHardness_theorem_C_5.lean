-- Prove2me | solution 1 for CoupledMinMaxHardness.theorem_C_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:03:41.692486+00:00
-- url     : https://prove2.me/submissions/c5bf3e27-1eb5-4f15-a21f-7774f1abbceb

import Mathlib
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry
import Definitions.hex_11.hex_06.Def_CoupledMinMaxHardness_MinMax

set_option autoImplicit false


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


open CoupledMinMaxHardness in
theorem solution {d : ℕ} (F : (Fin d → ℝ) → Fin d → ℝ) (hF : ∀ x ∈ cube d, F x ∈ cube d)
    (K : Set (Fin d → ℝ)) (hKconv : Convex ℝ K) (hKclosed : IsClosed K) (hK : K ⊆ cube d)
    (α : ℝ) :
    (∀ x ∈ K, nrm (x - proj K (x - F x)) ≤ α →
      ∀ x' ∈ K, dot (F x) (x' - x) ≥ -(2 * α * Real.sqrt d)) ∧
    (∀ x ∈ K, (∀ x' ∈ K, dot (F x) (x' - x) ≥ -α) →
      nrm (x - proj K (x - F x)) ≤ Real.sqrt α) := by
  have hKc : IsCompact K := (isCompact_Icc (a := (0 : Fin d → ℝ)) (b := 1)).of_isClosed_subset
    hKclosed hK
  refine ⟨fun x hx hfix x' hx' => ?_, fun x hx hvi => ?_⟩
  · obtain ⟨hp, hvi⟩ := MSC2.proj_spec K hKc hKconv ⟨x, hx⟩ (x - F x)
    set p := proj K (x - F x)
    have h1 := hvi x' hx'
    -- F(x)ᵀ(x' - x) = (x - p)ᵀ(x' - p)·(-1) ... decomposition
    have e : dot (F x) (x' - x) =
        -dot (x - F x - p) (x' - p) + dot (x - p) (x' - p) - dot (F x) (x - p) := by
      simp only [dot, Pi.sub_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have c1 := MSH.abs_dot_le (x - p) (x' - p)
    have c2 := MSH.abs_dot_le (F x) (x - p)
    have n1 : nrm (x' - p) ≤ Real.sqrt d := MSH.nrm_cube_sub_le _ _ (hK hx') (hK hp)
    have n2 : nrm (F x) ≤ Real.sqrt d := by
      have := MSH.nrm_cube_sub_le (F x) 0 (hF x (hK hx)) ⟨le_refl _, zero_le_one⟩
      simpa using this
    have hα : 0 ≤ α := (MSH.nrm_nonneg _).trans hfix
    have k1 : nrm (x - p) * nrm (x' - p) ≤ α * Real.sqrt d :=
      mul_le_mul hfix n1 (MSH.nrm_nonneg _) hα
    have k2 : nrm (F x) * nrm (x - p) ≤ Real.sqrt d * α :=
      mul_le_mul n2 hfix (MSH.nrm_nonneg _) (Real.sqrt_nonneg _)
    rw [e]
    linarith [neg_abs_le (dot (x - p) (x' - p)), le_abs_self (dot (F x) (x - p))]
  · have hα : 0 ≤ α := by
      have := hvi x hx; simp [dot] at this; linarith
    have h := MSC2.proj_residual K hKc hKconv x (F x) hx α hvi
    exact Real.le_sqrt_of_sq_le h
